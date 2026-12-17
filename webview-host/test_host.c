/* End-to-end test of orb-webview-host through the LeanUI client (lean_ui_webview_ipc.c), with
 * no compositor: load a page, read pixels, JS round trips, click, type, resize.
 *   ORB_WEBVIEW_HOST=/path/orb-webview-host test-webview-host [out.ppm] */
#define _GNU_SOURCE
#include "lean_ui_webview_ipc.h"
#include <arpa/inet.h>
#include <netinet/in.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

static char inbox[4096];
static int failures;

static void on_msg(void *ctx, const char *msg, size_t n) {
    (void)ctx;
    size_t len = strlen(inbox);
    if (len + n + 2 < sizeof inbox) {
        memcpy(inbox + len, msg, n);
        inbox[len + n] = '\n';
        inbox[len + n + 1] = '\0';
    }
}

static double now_s(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec / 1e9;
}

static void check(int ok, const char *what) {
    printf("%s %s\n", ok ? "ok  " : "FAIL", what);
    if (!ok) failures++;
}

static uint8_t *rgba;
static size_t cap;
static uint32_t fw, fh, frames, dmabuf_frames, opaque_frames;

/* Takes the newest frame of either kind into rgba/fw/fh. A LINEAR DMA-BUF is read through mmap; a
 * tiled one (real GPUs) only reports its size. Like LeanUI, a DMA-BUF is released late: only once
 * the next one arrives, so WebKit must keep rendering on FRAME_SHOWN alone. */
static int take_any(LeanUiWvHost *h) {
    static uint32_t held;
    LeanUiWvFrame f;
    if (lean_ui_wvh_take_frame(h, &rgba, &cap, &fw, &fh)) return frames++, 1;
    if (!lean_ui_wvh_take_dmabuf(h, &f)) return 0;
    lean_ui_wvh_release_id(h, held), held = f.dmabuf.id, frames++, dmabuf_frames++;
    fw = f.dmabuf.width, fh = f.dmabuf.height;
    size_t row = (size_t)fw * 4, size = (size_t)f.dmabuf.strides[0] * fh + f.dmabuf.offsets[0];
    const uint8_t *src = (f.dmabuf.modifier_lo | f.dmabuf.modifier_hi) ? MAP_FAILED
        : mmap(NULL, size, PROT_READ, MAP_SHARED, f.fds[0], 0);
    uint8_t *grown = row * fh > cap ? realloc(rgba, row * fh) : rgba;
    if (grown) rgba = grown, cap = row * fh > cap ? row * fh : cap;
    if (src == MAP_FAILED || !grown) {
        if (src != MAP_FAILED) munmap((void *)src, size);
        opaque_frames++;
        return 1;
    }
    for (uint32_t y = 0; y < fh; y++)
        for (uint32_t x = 0; x < fw; x++) {
            const uint8_t *q = src + f.dmabuf.offsets[0] + (size_t)y * f.dmabuf.strides[0] + x * 4;
            uint8_t *d = rgba + (size_t)y * row + x * 4;
            d[0] = q[2], d[1] = q[1], d[2] = q[0], d[3] = q[3];
        }
    munmap((void *)src, size);
    return 1;
}

/* Pumps until the page has posted a message containing `needle`. Frames are consumed meanwhile,
 * as LeanUI's loop does: WebKit holds rendering, and the input events it dispatches with
 * rendering updates, until the previous frame is acknowledged. */
static int wait_msg(LeanUiWvHost *h, const char *needle, double timeout) {
    for (double end = now_s() + timeout; now_s() < end;) {
        if (strstr(inbox, needle)) return 1;
        if (lean_ui_wvh_pump(h, 50, on_msg, NULL) < 0) return 0;
        take_any(h);
    }
    if (strstr(inbox, needle)) return 1;
    printf("     waited for %s; %u frames so far; inbox: %s\n", needle, frames, inbox);
    return 0;
}

/* Pumps until a frame of the given size arrives whose pixel (x, y) is close to `want` (RGB). */
static int wait_frame(LeanUiWvHost *h, uint32_t w, uint32_t ht, uint32_t x, uint32_t y, const uint8_t want[3], double timeout) {
    for (double end = now_s() + timeout; now_s() < end;) {
        if (lean_ui_wvh_pump(h, 50, on_msg, NULL) < 0) return 0;
        if (!take_any(h)) continue;
        if (fw != w || fh != ht) continue;
        if (opaque_frames) return 1; /* tiled DMA-BUF: size only */
        const uint8_t *p = rgba + ((size_t)y * fw + x) * 4;
        if (abs(p[0] - want[0]) < 8 && abs(p[1] - want[1]) < 8 && abs(p[2] - want[2]) < 8) return 1;
    }
    const uint8_t *p = rgba && x < fw && y < fh ? rgba + ((size_t)y * fw + x) * 4 : NULL;
    printf("     no match after %u frames; last %ux%u, pixel %d,%d,%d\n", frames, fw, fh, p ? p[0] : -1, p ? p[1] : -1, p ? p[2] : -1);
    return 0;
}

static void input_text(LeanUiWvHost *h, uint32_t kind, int32_t a, int32_t b, uint32_t c, const char *text) {
    uint32_t ev[5] = {kind, (uint32_t)a, (uint32_t)b, c, 0};
    lean_ui_wvh_send(h, ORB_WV_INPUT, ev, sizeof ev, text, text ? strlen(text) : 0);
}
#define input(h, kind, a, b, c) input_text(h, kind, a, b, c, NULL)

static int kill_web_process(pid_t host_pid) {
    char path[128], exe[4096];
    snprintf(path, sizeof path, "/proc/%d/task/%d/children", host_pid, host_pid);
    FILE *children = fopen(path, "r");
    if (!children) return 0;
    int pid, killed = 0;
    while (!killed && fscanf(children, "%d", &pid) == 1 && pid > 0) {
        int fd = (int)syscall(SYS_pidfd_open, pid, 0);
        if (fd < 0) continue;
        snprintf(path, sizeof path, "/proc/%d/exe", pid);
        ssize_t len = readlink(path, exe, sizeof exe - 1);
        if (len > 0) {
            exe[len] = '\0';
            const char *name = strrchr(exe, '/');
            if (name && !strcmp(name + 1, "WPEWebProcess"))
                killed = syscall(SYS_pidfd_send_signal, fd, SIGKILL, NULL, 0) == 0;
        }
        close(fd);
    }
    fclose(children);
    return killed;
}

static void test_crash_recovery(LeanUiWvHost *h) {
    static const char uri[] = "data:text/html,<!doctype html><input id=t><script>"
        "const post=m=>window.webkit.messageHandlers.orbNative.postMessage(m);post('w4-ready')</script>";
    const uint8_t fresh[3] = {128, 64, 32};
    int ok = 0;
    inbox[0] = '\0';
    lean_ui_wvh_send(h, ORB_WV_LOAD_URI, uri, strlen(uri), NULL, 0);
    check(wait_msg(h, "w4-ready\n", 10) && wait_msg(h, "{\"command\":\"__leanui_loaded\"}", 10),
          "W4-5: crash fixture is loaded");
    input(h, ORB_WV_IN_FOCUS, 1, 0, 0);
    free(lean_ui_wvh_eval(h, "const field = document.getElementById('t');"
        "field.addEventListener('compositionupdate', e => post('w4-preedit:' + e.data));"
        "document.addEventListener('mousedown', e => { e.preventDefault(); post('w4-held:' + e.buttons); });"
        "field.focus()", 5000, &ok, on_msg, NULL));
    check(wait_msg(h, "\"__leanui_ime\",\"args\":{\"focus\":1", 10), "W4-5: input acquires IME focus");
    input_text(h, ORB_WV_IN_IME_PREEDIT, 2, 2, 0, "ni");
    check(wait_msg(h, "w4-preedit:ni\n", 10), "W4-5: composition is active before the crash");
    input(h, ORB_WV_IN_BUTTON, 20, 20, 0x110 | 0x10000);
    check(wait_msg(h, "w4-held:1\n", 10), "W4-5: primary button is held before the crash");

    inbox[0] = '\0';
    int killed = kill_web_process(h->pid);
    check(killed, "W4-5: SIGKILL the host's WPEWebProcess");
    if (!killed) return;
    check(wait_msg(h, "\"__leanui_ime\",\"args\":{\"focus\":0", 10), "W4-5: crash resets IME focus");
    check(wait_msg(h, "{\"command\":\"__leanui_loaded\"}", 30) && wait_msg(h, "w4-ready\n", 10),
          "W4-5: host automatically reloads the document");
    free(lean_ui_wvh_eval(h, "document.addEventListener('mousemove', e => {"
        "post('w4-move:' + e.buttons); document.body.style.background = 'rgb(128,64,32)'; }, {once:true})",
        5000, &ok, on_msg, NULL));
    input(h, ORB_WV_IN_MOVE, 60, 40, 0);
    check(wait_frame(h, 632, 320, 600, 300, fresh, 10), "W4-5: fresh input drives a new frame");
    check(wait_msg(h, "w4-move:0\n", 5), "W4-5: first motion after reload has no held buttons");
}

static void send_fast_flick(LeanUiWvHost *h) {
    for (int i = 0; i < 4; i++) {
        input(h, ORB_WV_IN_SCROLL, 0, 48 * 64, 1 | 2);
        usleep(8000);
        lean_ui_wvh_pump(h, 2, on_msg, NULL);
        take_any(h);
    }
    input(h, ORB_WV_IN_SCROLL, 0, 0, 1 | 2 | 4);
    for (double end = now_s() + 0.02; now_s() < end;) lean_ui_wvh_pump(h, 5, on_msg, NULL), take_any(h);
}

static int start_loopback_http(uint16_t *out_port) {
    int srv = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    if (srv < 0) return -1;
    struct sockaddr_in addr = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t alen = sizeof addr;
    if (bind(srv, (struct sockaddr *)&addr, sizeof addr) || listen(srv, 4) ||
        getsockname(srv, (struct sockaddr *)&addr, &alen)) {
        close(srv);
        return -1;
    }
    *out_port = ntohs(addr.sin_port);
    return srv;
}

static void pump_loopback_http(int srv) {
    static const char body[] =
        "<!doctype html><script>window.webkit.messageHandlers.orbNative.postMessage('w5-nav-b')</script>";
    char req[512], resp[256];
    int cfd;
    while (srv >= 0 && (cfd = accept4(srv, NULL, NULL, SOCK_CLOEXEC)) >= 0) {
        ssize_t r = recv(cfd, req, sizeof req, 0);
        (void)r;
        int n = snprintf(resp, sizeof resp,
            "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nContent-Length: %zu\r\nConnection: close\r\n\r\n%s",
            sizeof body - 1, body);
        ssize_t w = send(cfd, resp, (size_t)n, MSG_NOSIGNAL);
        (void)w;
        close(cfd);
    }
}

static int wait_http_msg(LeanUiWvHost *h, int srv, const char *needle, double timeout) {
    for (double end = now_s() + timeout; now_s() < end;) {
        pump_loopback_http(srv);
        if (strstr(inbox, needle)) return 1;
        if (lean_ui_wvh_pump(h, 15, on_msg, NULL) < 0) return 0;
        take_any(h);
    }
    pump_loopback_http(srv);
    return strstr(inbox, needle) != NULL;
}

static void test_kinetic_brake_and_inline_html_crash(LeanUiWvHost *h) {
    static const char html[] =
        "<!doctype html><body style='margin:0;height:9000px;background:rgb(40,120,200)'>"
        "<a id=lnk href='#' style='position:fixed;inset:0;display:block'>link</a>"
        "<script>const post=m=>window.webkit.messageHandlers.orbNative.postMessage(m);"
        "document.getElementById('lnk').addEventListener('click',e=>{e.preventDefault();post('w5-click:'+e.detail)});"
        "document.addEventListener('mousedown',e=>post('w5-down:b'+e.button+':d'+e.detail));"
        "post('w5-html-ready')</script></body>";
    const uint8_t blue[3] = {40, 120, 200};
    int ok = 0;
    inbox[0] = '\0';
    lean_ui_wvh_send(h, ORB_WV_LOAD_HTML, html, strlen(html), NULL, 0);
    check(wait_msg(h, "w5-html-ready\n", 10) && wait_msg(h, "{\"command\":\"__leanui_loaded\"}", 10),
          "W5-3b: inline ORB_WV_LOAD_HTML fixture loaded");
    inbox[0] = '\0';
    int killed = kill_web_process(h->pid);
    check(killed, "W5-3b: SIGKILL WPEWebProcess on inline HTML view");
    if (killed) {
        check(wait_msg(h, "{\"command\":\"__leanui_loaded\"}", 30) && wait_msg(h, "w5-html-ready\n", 10),
              "W5-3b: inline ORB_WV_LOAD_HTML automatically reloads after crash");
        check(wait_frame(h, 632, 320, 200, 150, blue, 10),
              "W5-3b: reloaded inline HTML renders fresh frame");
    }

    /* W5-3a: Clickpad tap during fast kinetic coasting brakes scroll without clicking links. */
    input(h, ORB_WV_IN_MOVE, 120, 120, 0);
    send_fast_flick(h);
    inbox[0] = '\0';
    input(h, ORB_WV_IN_BUTTON, 120, 120, 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, 120, 120, 0x110);
    for (double end = now_s() + 0.06; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    check(!strstr(inbox, "w5-click:") && !strstr(inbox, "w5-down:b0:"),
          "W5-3a: tap-to-brake during fast kinetic coast suppresses accidental link click");
    char *y1 = lean_ui_wvh_eval(h, "String(Math.round(window.scrollY))", 2000, &ok, on_msg, NULL);
    for (double end = now_s() + 0.06; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    char *y2 = lean_ui_wvh_eval(h, "String(Math.round(window.scrollY))", 2000, &ok, on_msg, NULL);
    check(y1 && y2 && atoi(y1) > 0 && !strcmp(y1, y2), "W5-3a: tap-to-brake halts kinetic coasting immediately");
    free(y1);
    free(y2);

    /* Stationary follow-up tap clicks immediately with detail=1 (never accidental detail=2). */
    inbox[0] = '\0';
    input(h, ORB_WV_IN_BUTTON, 120, 120, 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, 120, 120, 0x110);
    check(wait_msg(h, "w5-click:1\n", 5),
          "W5-3a: stationary tap after braking dispatches normal click with detail=1");

    /* Q5-1 & Q5-2: Long-held (> 65 ms) stationary braking tap + interleaved middle button
     * neither leaks phantom BUTTON1 nor promotes zero-displacement motion into a click. */
    free(lean_ui_wvh_eval(h, "document.addEventListener('mousedown', e => { if (e.button === 1) post('w5-mid:' + e.buttons); }, {once:true})",
        2000, &ok, on_msg, NULL));
    send_fast_flick(h);
    inbox[0] = '\0';
    input(h, ORB_WV_IN_BUTTON, 120, 120, 0x110 | 0x10000);
    usleep(68000);
    input(h, ORB_WV_IN_MOVE, 120, 120, 0);
    input(h, ORB_WV_IN_BUTTON, 120, 120, 0x112 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, 120, 120, 0x112);
    input(h, ORB_WV_IN_BUTTON, 120, 120, 0x110);
    for (double end = now_s() + 0.06; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    check(strstr(inbox, "w5-mid:4\n") != NULL && !strstr(inbox, "w5-click:") && !strstr(inbox, "w5-down:b0:"),
          "Q5-1/Q5-2: >65ms zero-displacement brake neither leaks phantom BUTTON1 nor promotes to click");

    /* Fast coast + press-and-drag promotes the braking press into a real POINTER_DOWN. */
    send_fast_flick(h);
    inbox[0] = '\0';
    input(h, ORB_WV_IN_BUTTON, 120, 120, 0x110 | 0x10000);
    input(h, ORB_WV_IN_MOVE, 160, 145, 0);
    input(h, ORB_WV_IN_BUTTON, 160, 145, 0x110);
    check(wait_msg(h, "w5-down:b0:d1\n", 5),
          "W5-3a: press-and-drag during fast coast promotes brake into real POINTER_DOWN");

    /* Q5-4: Navigating from ORB_WV_LOAD_HTML to an HTTP URI clears stale inline_html on crash reload. */
    uint16_t nav_port = 0;
    int srv = start_loopback_http(&nav_port);
    check(srv >= 0 && nav_port > 0, "Q5-4: loopback HTTP server started");
    if (srv >= 0) {
        char nav_js[128];
        snprintf(nav_js, sizeof nav_js, "window.location.href = 'http://127.0.0.1:%u/b'", (unsigned)nav_port);
        inbox[0] = '\0';
        free(lean_ui_wvh_eval(h, nav_js, 2000, &ok, on_msg, NULL));
        check(wait_http_msg(h, srv, "w5-nav-b\n", 10) && wait_http_msg(h, srv, "{\"command\":\"__leanui_loaded\"}", 10),
              "Q5-4: navigated from inline HTML to document B");
        inbox[0] = '\0';
        killed = kill_web_process(h->pid);
        check(killed, "Q5-4: SIGKILL WPEWebProcess after in-page navigation from inline HTML");
        if (killed) {
            check(wait_http_msg(h, srv, "w5-nav-b\n", 30) && !strstr(inbox, "w5-html-ready"),
                  "Q5-4: crash recovery reloads navigated document B instead of stale inline HTML A");
        }
        close(srv);
    }
}

static const char *page =
    "<!doctype html><html><body style='margin:0;background:#ff0000'>"
    "<div id=box style='position:absolute;left:0;top:0;width:100px;height:100px;background:#0000ff;cursor:pointer'></div>"
    "<input id=t style='position:absolute;left:150px;top:20px;width:100px;height:24px'>"
    "<span id=txt style='position:absolute;left:150px;top:60px;font:16px sans-serif'>hello</span>"
    "<script>const post = m => window.webkit.messageHandlers.orbNative.postMessage(m);"
    "window.__orbReceive = m => post('echo:' + m);"
    "document.getElementById('box').addEventListener('mousemove', e => {"
    "if (e.buttons & 1) post('held:' + e.clientX + ',' + e.clientY); });"
    "document.getElementById('box').addEventListener('mouseup', e => post('up:' + e.clientX + ',' + e.clientY));"
    "document.getElementById('box').addEventListener('click', e => post('click:' + e.clientX + ',' + e.clientY));"
    "document.getElementById('box').addEventListener('dblclick', e => post('dblclick:' + e.detail));"
    "document.getElementById('t').addEventListener('input', e => post('typed:' + e.target.value));"
    "document.getElementById('t').addEventListener('focus', () => post('focused'));"
    "document.addEventListener('keydown', e => post('kd:' + e.key));"
    "document.addEventListener('mousedown', e => post('md:' + e.clientX + ',' + e.clientY + ',' + e.target.id + ',' + e.button));"
    "post('ready');</script></body></html>";

int main(int argc, char **argv) {
    const uint8_t red[3] = {255, 0, 0}, blue[3] = {0, 0, 255}, green[3] = {0, 128, 0};
    setenv("ORB_COLOR_SCHEME", "dark", 0);
    double t0 = now_s();
    if (!(rgba = malloc(cap = 320 * 200 * 4))) return 1;
    /* Ask for DMA-BUFs: WebKit sends them when it renders on a GPU, SHM (copied) otherwise. */
    LeanUiWvHost *h = lean_ui_wvh_spawn(320, 200, 120, ORB_WV_CAP_DMABUF);
    check(h != NULL, "host spawned and said hello");
    if (!h) return 1;
    printf("     spawn %.0f ms\n", (now_s() - t0) * 1000);

    t0 = now_s();
    lean_ui_wvh_send(h, ORB_WV_LOAD_HTML, page, strlen(page), NULL, 0);
    check(wait_msg(h, "ready\n", 30), "page loaded and posted through orbNative");
    check(wait_msg(h, "{\"command\":\"__leanui_loaded\"}", 10), "host emits __leanui_loaded on WEBKIT_LOAD_FINISHED");
    check(wait_frame(h, 320, 200, 300, 180, red, 30), "first frame: 320x200, red background");
    const uint8_t *px = rgba + ((size_t)50 * fw + 50) * 4;
    check(opaque_frames || (fw == 320 && px[0] < 8 && px[1] < 8 && px[2] > 247), "same frame: blue box at (50, 50)");
    printf("     first frame %.0f ms\n", (now_s() - t0) * 1000);

    int ok = 0;
    char *r = lean_ui_wvh_eval(h, "const s = document.getElementById('txt').getBoundingClientRect(); s.width + 'x' + s.height", 10000, &ok, on_msg, NULL);
    double tw = 0, th = 0;
    check(ok && r && sscanf(r, "%lfx%lf", &tw, &th) == 2 && tw > 20 && th > 10, "fonts load: 'hello' at 16px has real metrics");
    printf("     'hello' box %s\n", r ? r : "(none)");
    free(r);
    r = lean_ui_wvh_eval(h, "6 * 7", 10000, &ok, on_msg, NULL);
    check(ok && r && !strcmp(r, "42"), "eval 6 * 7 = 42");
    free(r);
    r = lean_ui_wvh_eval(h, "matchMedia('(prefers-color-scheme: dark)').matches + ',' + matchMedia('(prefers-color-scheme: light)').matches", 10000, &ok, on_msg, NULL);
    check(ok && r && !strcmp(r, "true,false"), "WPE_SETTING_DARK_MODE drives prefers-color-scheme: dark");
    free(r);
    r = lean_ui_wvh_eval(h, "throw new Error('boom')", 10000, &ok, on_msg, NULL);
    check(!ok && r && strstr(r, "boom"), "eval error is reported");
    free(r);

    lean_ui_wvh_send(h, ORB_WV_POST_MESSAGE, "ping", 4, NULL, 0);
    check(wait_msg(h, "echo:ping\n", 10), "postMessage reaches window.__orbReceive");

    input(h, ORB_WV_IN_MOVE, 40, 30, 0);
    input(h, ORB_WV_IN_BUTTON, 40, 30, 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, 40, 30, 0x110);
    check(wait_msg(h, "click:40,30\n", 10), "stationary click lands at the right coordinates");
    check(wait_msg(h, "\"__leanui_cursor\",\"args\":\"pointer\"", 5), "the page's CSS cursor reaches LeanUI");
    input(h, ORB_WV_IN_MOVE, 48, 33, 0); /* 8 px clickpad drift between double-click presses */
    input(h, ORB_WV_IN_BUTTON, 48, 33, 0x110 | 0x10000);
    input(h, ORB_WV_IN_MOVE, 49, 34, 0);
    input(h, ORB_WV_IN_BUTTON, 49, 34, 0x110);
    check(wait_msg(h, "dblclick:2\n", 5), "clickpad double-click with drift fires DOM dblclick");
    check(wait_msg(h, "held:49,34\n", 2), "a one-pixel drag reaches the page with the primary button held");
    check(wait_msg(h, "up:49,34\n", 2), "release uses the actual cursor position after a short drag");

    input(h, ORB_WV_IN_MOVE, 200, 30, 0);
    input(h, ORB_WV_IN_BUTTON, 200, 30, 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, 200, 30, 0x110);
    if (!wait_msg(h, "focused\n", 10)) {
        r = lean_ui_wvh_eval(h, "const r = document.getElementById('t').getBoundingClientRect(); "
                                "(document.elementFromPoint(200, 30) || {}).id + ' ' + JSON.stringify(r) + ' hasFocus=' + document.hasFocus()",
                             5000, &ok, on_msg, NULL);
        printf("     at (200,30): %s\n", r ? r : "(none)");
        free(r);
        check(0, "clicking the input focuses it");
    } else check(1, "clicking the input focuses it");
    const int keys[] = {35, 18, 38, 38, 24}; /* evdev h e l l o */
    for (int i = 0; i < 5; i++) input(h, ORB_WV_IN_KEY, keys[i], 1, 0), input(h, ORB_WV_IN_KEY, keys[i], 0, 0);
    if (!wait_msg(h, "typed:hello\n", 10)) {
        r = lean_ui_wvh_eval(h, "document.activeElement.id + '|' + document.getElementById('t').value", 5000, &ok, on_msg, NULL);
        printf("     focus|value: %s\n", r ? r : "(none)");
        free(r);
        check(0, "typing reaches the focused input");
    } else check(1, "typing reaches the focused input");
    /* IME: focus turns text-input on in LeanUI; a commit replaces the composition; deletions count bytes. */
    check(strstr(inbox, "\"__leanui_ime\",\"args\":{\"focus\":1") != NULL, "the focused input asks LeanUI for the IME");
    input_text(h, ORB_WV_IN_IME_PREEDIT, 2, 2, 0, "ni");
    input_text(h, ORB_WV_IN_IME_COMMIT, 0, 0, 0, "\xe4\xbd\xa0\xe5\xa5\xbd"); /* 你好 */
    input_text(h, ORB_WV_IN_IME_PREEDIT, 0, 0, 0, "");
    check(wait_msg(h, "typed:hello\xe4\xbd\xa0\xe5\xa5\xbd\n", 10), "an IME commit replaces its composition");
    input_text(h, ORB_WV_IN_IME_COMMIT, 3, 0, 0, "");
    check(wait_msg(h, "typed:hello\xe4\xbd\xa0\n", 10), "an IME deletion of 3 bytes removes one character");

    /* Drag-select #txt ("hello") and copy with Ctrl+C, then paste into #t with Ctrl+V. */
    r = lean_ui_wvh_eval(h, "const _r = document.getElementById('txt').getBoundingClientRect(); "
                            "Math.round(_r.left) + ',' + Math.round(_r.right) + ',' + Math.round(_r.top + _r.height/2)",
                         5000, &ok, on_msg, NULL);
    int tx0 = 0, tx1 = 0, ty = 0;
    if (r) sscanf(r, "%d,%d,%d", &tx0, &tx1, &ty);
    free(r);
    input(h, ORB_WV_IN_MOVE, tx0 + 2, ty, 0);
    input(h, ORB_WV_IN_BUTTON, tx0 + 2, ty, 0x110 | 0x10000);
    for (double end = now_s() + 0.05; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, tx0 + 15, ty, 0);
    for (double end = now_s() + 0.05; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, tx1 - 2, ty, 0);
    for (double end = now_s() + 0.05; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_BUTTON, tx1 - 2, ty, 0x110);
    for (double end = now_s() + 0.1; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.getSelection().toString()", 5000, &ok, on_msg, NULL);
    check(ok && r && !strcmp(r, "hello"), "pointer drag selects text");
    free(r);
    /* Ctrl+C (keysym 'c' = 0x63 with WPE_MODIFIER_KEYBOARD_CONTROL = 1). */
    uint32_t c_down[5] = {ORB_WV_IN_KEY, 0x63, 1, ORB_WV_KEY_KEYSYM, 1};
    uint32_t c_up[5]   = {ORB_WV_IN_KEY, 0x63, 0, ORB_WV_KEY_KEYSYM, 1};
    lean_ui_wvh_send(h, ORB_WV_INPUT, c_down, sizeof c_down, NULL, 0);
    lean_ui_wvh_send(h, ORB_WV_INPUT, c_up, sizeof c_up, NULL, 0);
    for (double end = now_s() + 0.3; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    /* Clear #t, then paste via Ctrl+V and verify exact single paste ("hello"). */
    r = lean_ui_wvh_eval(h, "document.getElementById('t').value = ''; 'ok'", 5000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_MOVE, 200, 30, 0);
    input(h, ORB_WV_IN_BUTTON, 200, 30, 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, 200, 30, 0x110);
    for (double end = now_s() + 0.2; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    uint32_t v_down[5] = {ORB_WV_IN_KEY, 0x76, 1, ORB_WV_KEY_KEYSYM, 1};
    uint32_t v_up[5]   = {ORB_WV_IN_KEY, 0x76, 0, ORB_WV_KEY_KEYSYM, 1};
    lean_ui_wvh_send(h, ORB_WV_INPUT, v_down, sizeof v_down, NULL, 0);
    lean_ui_wvh_send(h, ORB_WV_INPUT, v_up, sizeof v_up, NULL, 0);
    for (double end = now_s() + 0.3; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "document.getElementById('t').value", 5000, &ok, on_msg, NULL);
    printf("     input after Ctrl+C/Ctrl+V: '%s'\n", r ? r : "(none)");
    check(ok && r && !strcmp(r, "hello"), "Ctrl+C copies selection and Ctrl+V pastes it once");
    free(r);

    r = lean_ui_wvh_eval(h, "document.body.style.background = '#008000'; 'ok'", 10000, &ok, on_msg, NULL);
    free(r);
    uint32_t size[3] = {160, 100, 120};
    lean_ui_wvh_send(h, ORB_WV_RESIZE, size, sizeof size, NULL, 0);
    check(wait_frame(h, 160, 100, 150, 90, green, 10), "resize to 160x100 repaints, new background");

    uint32_t hidpi[3] = {320, 200, 240};
    lean_ui_wvh_send(h, ORB_WV_RESIZE, hidpi, sizeof hidpi, NULL, 0);
    check(wait_frame(h, 320, 200, 150, 150, blue, 10), "scale 2: 320x200 buffer, 100px box covers 200 px");

    r = lean_ui_wvh_eval(h, "document.body.style.height = '4000px'; window.scrollTo(0, 0); window.__wheels = 0;"
                            "addEventListener('wheel', () => window.__wheels++, {passive: true}); 'ok'", 5000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_MOVE, 80, 60, 0);
    /* Discrete wheel ticks, not the legacy finger encoding that adds inertia. */
    for (int i = 0; i < 3; i++) input(h, ORB_WV_IN_SCROLL, 0, 60 * 64, 1);
    for (double end = now_s() + 1; now_s() < end;) lean_ui_wvh_pump(h, 50, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "scrollY + ',' + window.__wheels", 2000, &ok, on_msg, NULL);
    int sy = 0, wc = 0;
    check(r && sscanf(r, "%d,%d", &sy, &wc) == 2 && sy == 180 && wc >= 1,
          "wheel scrolls the page (exact coalesced distance) and fires wheel listeners");
    free(r);

    /* HiDPI (scale 2: 320x200 buffer -> 160x100 logical): verify pointer coordinates land at the
     * exact logical pixel (not scaled twice!) and left-button drag selects text. */
    r = lean_ui_wvh_eval(h,
        "window.scrollTo(0, 0); document.body.innerHTML = '<div id=\"t\" style=\"position:fixed;left:10px;top:40px;font:16px monospace;user-select:text\">HELLO_SELECTION</div>';"
        "window.__buttons=[];for(const k of ['mousedown','mouseup'])addEventListener(k,e=>window.__buttons.push(e.buttons),{once:true});"
        "window.__md = ''; addEventListener('mousedown', e => window.__md = Math.round(e.clientX)+','+Math.round(e.clientY), {once:true}); 'ok'",
        5000, &ok, on_msg, NULL);
    free(r);
    for (double end = now_s() + 0.15; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    /* Device (24, 96) at scale 2 -> logical (12, 48), inside #t (left=10, top=40, height~18). */
    input(h, ORB_WV_IN_MOVE, 24, 96, 0);
    input(h, ORB_WV_IN_BUTTON, 24, 96, 0x110 | 0x10000);
    input(h, ORB_WV_IN_MOVE, 180, 96, 0);
    input(h, ORB_WV_IN_BUTTON, 180, 96, 0x110);
    for (double end = now_s() + 0.25; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.__md + '|' + window.getSelection().toString()", 2000, &ok, on_msg, NULL);
    printf("     hidpi click+select: %s\n", r ? r : "(null)");
    char *buttons = lean_ui_wvh_eval(h, "window.__buttons.join(',')", 2000, &ok, on_msg, NULL);
    printf("     DOM mousedown,mouseup buttons: %s\n", buttons ? buttons : "(null)");
    check(buttons && !strcmp(buttons, "1,0"), "DOM reports held buttons after each transition");
    free(buttons);
    check(r && strstr(r, "12,48|") != NULL && strstr(r, "HELLO") != NULL,
          "scale 2 pointer coordinates match logical px and drag selects text");
    free(r);

    /* Fractional scale 1.6 (scale120 = 192, e.g. MacBook Air 2560x1664 @ 1.6x): check buffer size,
     * devicePixelRatio, and click+drag hit coordinates. */
    uint32_t frac[3] = {320, 200, 192};
    lean_ui_wvh_send(h, ORB_WV_RESIZE, frac, sizeof frac, NULL, 0);
    for (double end = now_s() + 0.3; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h,
        /* The previous drag selected this same text. Start outside drag-and-drop state
         * and require a new selection, not the one left over from scale 2. */
        "window.getSelection().removeAllRanges();"
        "addEventListener('mouseup', () => post('frac-up'), {once:true});"
        "window.__md2=''; addEventListener('mousedown', e => window.__md2 = Math.round(e.clientX)+','+Math.round(e.clientY), {once:true});"
        "window.devicePixelRatio + ',' + window.innerWidth + 'x' + window.innerHeight", 5000, &ok, on_msg, NULL);
    printf("     scale 1.6 metrics: buf=%ux%u dpr/inner=%s\n", fw, fh, r ? r : "(null)");
    free(r);
    /* Device (20, 77) at scale 1.6 -> logical (12.5, 48.1), inside #t (left=10, top=40). */
    inbox[0] = '\0';
    input(h, ORB_WV_IN_MOVE, 20, 77, 0);
    input(h, ORB_WV_IN_BUTTON, 20, 77, 0x110 | 0x10000);
    input(h, ORB_WV_IN_MOVE, 160, 77, 0);
    input(h, ORB_WV_IN_BUTTON, 160, 77, 0x110);
    check(wait_msg(h, "frac-up\n", 5), "scale 1.6 drag reaches mouseup before right-click");
    r = lean_ui_wvh_eval(h, "window.__md2 + '|' + window.getSelection().toString()", 2000, &ok, on_msg, NULL);
    printf("     scale 1.6 click+select: %s\n", r ? r : "(null)");
    check(r && strstr(r, "12,48|") != NULL && strstr(r, "HELLO") != NULL,
          "scale 1.6 pointer coordinates match logical px and drag selects text");
    free(r);

    /* Desktop hover capability (`@media (hover: hover)`) and right-click WebView context menu. */
    r = lean_ui_wvh_eval(h, "String(window.matchMedia('(hover: hover)').matches)", 2000, &ok, on_msg, NULL);
    check(r && !strcmp(r, "true"), "WPE headless display advertises mouse hover (@media (hover: hover))");
    free(r);
    inbox[0] = '\0';
    input(h, ORB_WV_IN_BUTTON, 40, 77, 0x111 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, 40, 77, 0x111);
    check(wait_msg(h, "\"__leanui_web_menu\"", 5) && strstr(inbox, "\"copy\":true") != NULL,
          "right-click on selected text emits __leanui_web_menu with copy enabled");

    /* Fractional scale 1.6 non-multiple-of-8 size (322x380) + subpixel 1px CSS borders:
     * buffer matches 322x380 1:1 (no 321x379 truncation) and all 7 subpixel chips keep both
     * top and bottom 1px borders without WebKit fractional deviceScaleFactor dropouts. */
    uint32_t frac_odd[3] = {322, 380, 192};
    lean_ui_wvh_send(h, ORB_WV_RESIZE, frac_odd, sizeof frac_odd, NULL, 0);
    r = lean_ui_wvh_eval(h,
        "document.body.style.cssText = 'margin:0;background:#212121;padding:8px 11px;font:13px sans-serif';"
        "document.body.innerHTML = [3.0,3.2,3.3,3.5,3.7,3.9,4.1].map(d => "
        "'<div style=\"margin-top:'+d+'px\"><span style=\"box-sizing:border-box;height:24px;padding:0 8px;"
        "border-radius:999px;background:rgba(134,174,228,0.14);border:1px solid rgba(134,174,228,0.38);"
        "display:inline-flex;align-items:center;color:#86aee4\">Goal</span></div>').join(''); 'ok'",
        5000, &ok, on_msg, NULL);
    free(r);
    /* Resize can deliver the new dimensions before the chips are painted. Sync on
     * the fixture's background, independently of the borders under test. */
    const uint8_t chip_bg[3] = {33, 33, 33};
    check(wait_frame(h, 322, 380, 0, 0, chip_bg, 10),
          "scale 1.6 odd buffer size 322x380 matches 1:1 without truncation");
    if (rgba && !opaque_frames && fw == 322 && fh == 380) {
        int chips = 0, border_ok = 0, in_seg = 0, top_b = 0, prev_b = 0, prev2_b = 0;
        for (uint32_t y = 0; y < fh; y++) {
            uint8_t blue = rgba[((size_t)y * fw + 45) * 4 + 2];
            if (blue > 35) {
                if (!in_seg) { in_seg = 1; top_b = blue; prev_b = blue; prev2_b = blue; }
                else { prev2_b = prev_b; prev_b = blue; }
            } else if (in_seg) {
                chips++;
                if (top_b > 75 && (prev_b > 75 || prev2_b > 75)) border_ok++;
                in_seg = 0;
            }
        }
        check(chips == 7 && border_ok == 7, "scale 1.6 preserves top and bottom 1px CSS borders across all 7 subpixel offsets");
    }

    /* Multi-frame touchpad gesture (3 ticks spaced 12 ms apart) engages kinetic coasting. */
    r = lean_ui_wvh_eval(h, "document.body.style.height = '12000px'; window.scrollTo(0, 0); 'ok'", 5000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_MOVE, 80, 60, 0);
    for (int i = 0; i < 3; i++) {
        input(h, ORB_WV_IN_SCROLL, 0, 48, 0); /* 30 logical px at scale 1.6 -> raw sum = 90 px */
        for (double end = now_s() + 0.014; now_s() < end;) lean_ui_wvh_pump(h, 5, on_msg, NULL), take_any(h);
    }
    for (double end = now_s() + 0.45; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(scrollY))", 2000, &ok, on_msg, NULL);
    int ksy = r ? atoi(r) : 0;
    printf("     kinetic scrollY after 90px gesture: %d\n", ksy);
    check(ksy > 110, "multi-frame touchpad scroll coasts smoothly with kinetic momentum");
    free(r);

    /* Subpx fallback timer (no axis_stop) + supra-linear flick acceleration + chained-flick momentum stacking. */
    const uint32_t subpx_finger = 1u | 2u;       /* ORB_WV_SCROLL_SUBPX | ORB_WV_SCROLL_FINGER */
    const uint32_t subpx_stop   = 1u | 2u | 4u;  /* + ORB_WV_SCROLL_STOP */
    const uint32_t wheel_stop   = 1u | 4u;       /* non-finger stop: resets any active kinetic coast */
    input(h, ORB_WV_IN_SCROLL, 0, 0, wheel_stop);
    r = lean_ui_wvh_eval(h, "document.body.style.height = '20000px'; window.scrollTo(0, 0); 'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    for (int i = 0; i < 4; i++) {
        input(h, ORB_WV_IN_SCROLL, 0, 14 * 64, subpx_finger); /* 14 logical px per tick (raw sum = 56 px) */
        for (double end = now_s() + 0.018; now_s() < end;) lean_ui_wvh_pump(h, 4, on_msg, NULL), take_any(h);
    }
    /* Deliberately omit ORB_WV_SCROLL_STOP first: 32 ms fallback timer must still engage coasting for is_subpx! */
    for (double end = now_s() + 0.85; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(scrollY))", 2000, &ok, on_msg, NULL);
    int single_flick = r ? atoi(r) : 0;
    printf("     subpx fallback single-flick scrollY (raw 56px): %d\n", single_flick);
    check(single_flick > 220, "is_subpx fallback timer engages supra-linear accelerated coasting");
    free(r);

    /* Chained-flick momentum stacking: two rapid same-direction flicks stack 0.75x coast velocity
     * (unstacked touch-down at 45 ms would cancel ~90% of flick 0's coast -> ~1.10x single_flick;
     * stacked reaches ~1.75x single_flick). */
    input(h, ORB_WV_IN_SCROLL, 0, 0, wheel_stop);
    r = lean_ui_wvh_eval(h, "window.scrollTo(0, 0); 'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    for (int flick = 0; flick < 2; flick++) {
        for (int i = 0; i < 4; i++) {
            input(h, ORB_WV_IN_SCROLL, 0, 14 * 64, subpx_finger);
            for (double end = now_s() + 0.018; now_s() < end;) lean_ui_wvh_pump(h, 4, on_msg, NULL), take_any(h);
        }
        input(h, ORB_WV_IN_SCROLL, 0, 0, subpx_stop);
        if (flick == 0) {
            /* Brief 45 ms coast before chaining the second flick (< 220 ms window). */
            for (double end = now_s() + 0.045; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
        }
    }
    for (double end = now_s() + 0.90; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(scrollY))", 2000, &ok, on_msg, NULL);
    int chained_flick = r ? atoi(r) : 0;
    printf("     chained two-flick scrollY: %d vs single %d\n", chained_flick, single_flick);
    check(chained_flick > single_flick * 7 / 5, "chained same-direction flicks stack kinetic momentum");
    free(r);

    /* Gentle scroll + soft lift-off deceleration samples + 70 ms lift-off gap still glides subtly. */
    input(h, ORB_WV_IN_SCROLL, 0, 0, wheel_stop);
    r = lean_ui_wvh_eval(h, "window.scrollTo(0, 0); 'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    const int gentle_deltas[5] = { 6 * 64, 6 * 64, 5 * 64, 48, 24 }; /* raw sum ~18 px */
    for (int i = 0; i < 5; i++) {
        input(h, ORB_WV_IN_SCROLL, 0, gentle_deltas[i], subpx_finger);
        for (double end = now_s() + 0.016; now_s() < end;) lean_ui_wvh_pump(h, 4, on_msg, NULL), take_any(h);
    }
    for (double end = now_s() + 0.070; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_SCROLL, 0, 0, subpx_stop);
    for (double end = now_s() + 0.65; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(scrollY))", 2000, &ok, on_msg, NULL);
    int gentle_y = r ? atoi(r) : 0;
    printf("     relaxed-finger gentle scrollY (raw ~18px): %d\n", gentle_y);
    check(gentle_y > 35, "relaxed-finger gentle scroll preserves subtle inertia past lift-off dip");
    free(r);

    /* Opposite-direction scroll while coasting brakes momentum immediately (never stacks forward). */
    input(h, ORB_WV_IN_SCROLL, 0, 0, wheel_stop);
    r = lean_ui_wvh_eval(h, "window.scrollTo(0, 1000); 'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    for (int i = 0; i < 4; i++) {
        input(h, ORB_WV_IN_SCROLL, 0, 20 * 64, subpx_finger);
        for (double end = now_s() + 0.016; now_s() < end;) lean_ui_wvh_pump(h, 4, on_msg, NULL), take_any(h);
    }
    input(h, ORB_WV_IN_SCROLL, 0, 0, subpx_stop);
    for (double end = now_s() + 0.040; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_SCROLL, 0, -10 * 64, subpx_finger);
    input(h, ORB_WV_IN_SCROLL, 0, 0, subpx_stop);
    r = lean_ui_wvh_eval(h, "String(Math.round(scrollY))", 2000, &ok, on_msg, NULL);
    int brake_y0 = r ? atoi(r) : 0;
    free(r);
    for (double end = now_s() + 0.30; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(scrollY))", 2000, &ok, on_msg, NULL);
    int brake_y1 = r ? atoi(r) : 0;
    free(r);
    check(brake_y1 <= brake_y0, "opposite-direction finger scroll brakes forward coast immediately");

    /* Moving fingers back onto the touchpad (ORB_WV_IN_MOVE) while coasting brakes inertia immediately. */
    input(h, ORB_WV_IN_SCROLL, 0, 0, wheel_stop);
    r = lean_ui_wvh_eval(h, "window.scrollTo(0, 1000); 'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_MOVE, 80, 60, 0);
    for (int i = 0; i < 4; i++) {
        input(h, ORB_WV_IN_SCROLL, 0, 20 * 64, subpx_finger);
        for (double end = now_s() + 0.016; now_s() < end;) lean_ui_wvh_pump(h, 4, on_msg, NULL), take_any(h);
    }
    input(h, ORB_WV_IN_SCROLL, 0, 0, subpx_stop);
    for (double end = now_s() + 0.040; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, 88, 66, 0);
    r = lean_ui_wvh_eval(h, "String(Math.round(scrollY))", 2000, &ok, on_msg, NULL);
    int move_brake_y0 = r ? atoi(r) : 0;
    free(r);
    for (double end = now_s() + 0.30; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(scrollY))", 2000, &ok, on_msg, NULL);
    int move_brake_y1 = r ? atoi(r) : 0;
    free(r);
    check(move_brake_y1 <= move_brake_y0, "moving fingers on touchpad during coast brakes inertia immediately");

    /* Horizontal kinetic coasting on a nested horizontal scroller survives a duplicate multi-axis axis_stop. */
    r = lean_ui_wvh_eval(h,
        "(() => { const d = document.createElement('div'); d.id='hscroll';"
        "d.style.cssText='position:fixed;left:0;top:0;width:200px;height:120px;overflow-x:auto;overflow-y:hidden';"
        "d.innerHTML='<div style=\"width:4000px;height:100px\"></div>'; document.body.appendChild(d); return 'ok'; })()",
        2000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_MOVE, 60, 60, 0);
    for (int i = 0; i < 4; i++) {
        input(h, ORB_WV_IN_SCROLL, 24 * 64, 0, subpx_finger);
        for (double end = now_s() + 0.016; now_s() < end;) lean_ui_wvh_pump(h, 4, on_msg, NULL), take_any(h);
    }
    r = lean_ui_wvh_eval(h, "String(Math.round(document.getElementById('hscroll').scrollLeft))", 2000, &ok, on_msg, NULL);
    int hx0 = r ? atoi(r) : 0;
    free(r);
    input(h, ORB_WV_IN_SCROLL, 0, 0, subpx_stop);
    for (double end = now_s() + 0.012; now_s() < end;) lean_ui_wvh_pump(h, 4, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_SCROLL, 0, 0, subpx_stop); /* duplicate second-axis stop must not cancel coast */
    for (double end = now_s() + 0.35; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(document.getElementById('hscroll').scrollLeft))", 2000, &ok, on_msg, NULL);
    int hx1 = r ? atoi(r) : 0;
    free(r);
    check(hx1 > hx0 + 40, "horizontal kinetic inertia coasts smoothly and ignores duplicate multi-axis axis_stop");

    /* Held BackSpace (0xff08) and Delete (0xffff) key-repeat deletes multiple characters continuously. */
    r = lean_ui_wvh_eval(h,
        "(() => { document.body.innerHTML = '<input id=\"rep\" value=\"abcdef\" style=\"position:fixed;left:10px;top:10px\">';"
        "const rEl = document.getElementById('rep'); rEl.focus(); rEl.setSelectionRange(3, 3); return 'ok'; })()",
        2000, &ok, on_msg, NULL);
    free(r);
    for (int i = 0; i < 2; i++) input(h, ORB_WV_IN_KEY, 0xff08, 1, ORB_WV_KEY_KEYSYM);
    input(h, ORB_WV_IN_KEY, 0xff08, 0, ORB_WV_KEY_KEYSYM);
    for (int i = 0; i < 2; i++) input(h, ORB_WV_IN_KEY, 0xffff, 1, ORB_WV_KEY_KEYSYM);
    input(h, ORB_WV_IN_KEY, 0xffff, 0, ORB_WV_KEY_KEYSYM);
    for (double end = now_s() + 0.20; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "document.getElementById('rep').value", 2000, &ok, on_msg, NULL);
    check(r && !strcmp(r, "af"), "repeated BackSpace and Delete KEY_DOWN events delete continuously");
    free(r);

    /* Page zoom: Ctrl+= (+0.1 twice -> 1.2x), Ctrl+- (-0.1 -> 1.1x), Ctrl+0 (reset -> 1.0x). */
    r = lean_ui_wvh_eval(h, "String(Math.round(window.innerWidth))", 2000, &ok, on_msg, NULL);
    int iw0 = r ? atoi(r) : 0;
    free(r);
    uint32_t zi_down[5] = {ORB_WV_IN_KEY, '=', 1, ORB_WV_KEY_KEYSYM, ORB_WV_MOD_CTRL};
    uint32_t zi_up[5]   = {ORB_WV_IN_KEY, '=', 0, ORB_WV_KEY_KEYSYM, ORB_WV_MOD_CTRL};
    for (int i = 0; i < 2; i++) {
        lean_ui_wvh_send(h, ORB_WV_INPUT, zi_down, sizeof zi_down, NULL, 0);
        lean_ui_wvh_send(h, ORB_WV_INPUT, zi_up, sizeof zi_up, NULL, 0);
    }
    for (double end = now_s() + 0.2; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(window.innerWidth))", 2000, &ok, on_msg, NULL);
    int iw_zoomed = r ? atoi(r) : 0;
    free(r);
    uint32_t zo_down[5] = {ORB_WV_IN_KEY, '-', 1, ORB_WV_KEY_KEYSYM, ORB_WV_MOD_CTRL};
    uint32_t zo_up[5]   = {ORB_WV_IN_KEY, '-', 0, ORB_WV_KEY_KEYSYM, ORB_WV_MOD_CTRL};
    lean_ui_wvh_send(h, ORB_WV_INPUT, zo_down, sizeof zo_down, NULL, 0);
    lean_ui_wvh_send(h, ORB_WV_INPUT, zo_up, sizeof zo_up, NULL, 0);
    for (double end = now_s() + 0.15; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(window.innerWidth))", 2000, &ok, on_msg, NULL);
    int iw_step_back = r ? atoi(r) : 0;
    free(r);
    uint32_t zr_down[5] = {ORB_WV_IN_KEY, '0', 1, ORB_WV_KEY_KEYSYM, ORB_WV_MOD_CTRL};
    uint32_t zr_up[5]   = {ORB_WV_IN_KEY, '0', 0, ORB_WV_KEY_KEYSYM, ORB_WV_MOD_CTRL};
    lean_ui_wvh_send(h, ORB_WV_INPUT, zr_down, sizeof zr_down, NULL, 0);
    lean_ui_wvh_send(h, ORB_WV_INPUT, zr_up, sizeof zr_up, NULL, 0);
    for (double end = now_s() + 0.2; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(window.innerWidth))", 2000, &ok, on_msg, NULL);
    int iw_reset = r ? atoi(r) : 0;
    printf("     zoom innerWidth: base=%d zoomed=%d step_back=%d reset=%d\n", iw0, iw_zoomed, iw_step_back, iw_reset);
    check(iw0 > 0 && iw_zoomed < iw0 && iw_step_back > iw_zoomed && iw_reset == iw0,
          "Ctrl+=/Ctrl+-/Ctrl+0 zoom in, zoom out, and reset page zoom level");
    free(r);

    /* Non-US layout keysym (French 'é' = 0x00e9) + reload __leanui_loaded recovery. */
    r = lean_ui_wvh_eval(h, "document.body.innerHTML = '<input id=\"fr\">'; const el = document.getElementById('fr'); el.focus();"
                            "window.__frkd = ''; addEventListener('keydown', e => window.__frkd += e.key); 'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    uint32_t fr_down[5] = {ORB_WV_IN_KEY, 0x00e9, 1, ORB_WV_KEY_KEYSYM, 0};
    uint32_t fr_up[5]   = {ORB_WV_IN_KEY, 0x00e9, 0, ORB_WV_KEY_KEYSYM, 0};
    lean_ui_wvh_send(h, ORB_WV_INPUT, fr_down, sizeof fr_down, NULL, 0);
    lean_ui_wvh_send(h, ORB_WV_INPUT, fr_up, sizeof fr_up, NULL, 0);
    for (double end = now_s() + 0.2; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.__frkd + '|' + document.getElementById('fr').value", 2000, &ok, on_msg, NULL);
    printf("     non-US keysym 0x00e9 kd|val: %s\n", r ? r : "(null)");
    check(r && strstr(r, "\xc3\xa9") != NULL, "non-US keysym absent from US keymap dispatches with fallback keycode");
    free(r);

    /* QWERTY International dead-key preedit + composed accents on <textarea> (OrbIme). */
    r = lean_ui_wvh_eval(h, "document.body.innerHTML = '<textarea id=\"ta\"></textarea>';"
                            "const ta = document.getElementById('ta'); ta.focus();"
                            "window.__comp = []; ta.addEventListener('compositionupdate', e => window.__comp.push(e.data)); 'ok'",
                            2000, &ok, on_msg, NULL);
    free(r);
    for (double end = now_s() + 0.1; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_KEY, 'c', 1, ORB_WV_KEY_KEYSYM);
    input(h, ORB_WV_IN_KEY, 'c', 0, 0);
    input_text(h, ORB_WV_IN_IME_PREEDIT, 1, 1, 0, "'");
    for (double end = now_s() + 0.1; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "document.getElementById('ta').value + '|' + window.__comp.join(',')", 2000, &ok, on_msg, NULL);
    check(r && strcmp(r, "c'|'") == 0, "dead-acute preedit displays underlined apostrophe inside <textarea>");
    free(r);
    input_text(h, ORB_WV_IN_IME_COMMIT, 0, 0, 0, "\xc3\xa9");
    input_text(h, ORB_WV_IN_IME_PREEDIT, 0, 0, 0, "");
    input_text(h, ORB_WV_IN_IME_PREEDIT, 1, 1, 0, "`");
    input_text(h, ORB_WV_IN_IME_PREEDIT, 0, 0, 0, ""); /* cancelled dead-grave */
    input_text(h, ORB_WV_IN_IME_PREEDIT, 1, 1, 0, "'");
    input_text(h, ORB_WV_IN_IME_COMMIT, 0, 0, 0, "'");  /* dead-acute + Space -> literal "'" */
    input_text(h, ORB_WV_IN_IME_PREEDIT, 0, 0, 0, "");
    input_text(h, ORB_WV_IN_IME_PREEDIT, 1, 1, 0, "'");
    input_text(h, ORB_WV_IN_IME_COMMIT, 0, 0, 0, "'s"); /* macOS us(intl) .XCompose: dead-acute + s -> "'s" */
    input_text(h, ORB_WV_IN_IME_PREEDIT, 0, 0, 0, "");
    for (double end = now_s() + 0.15; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "document.getElementById('ta').value", 2000, &ok, on_msg, NULL);
    printf("     textarea dead-key sequence result: %s\n", r ? r : "(null)");
    check(r && strcmp(r, "c\xc3\xa9''s") == 0, "dead-key composition commits é, cancels grave, and commits 1-byte and 2-byte us(intl) sequences");
    free(r);

    /* Touchpad/wheel scroll while pointer rests over floating .dock sibling reaches true bottom of .scroll. */
    r = lean_ui_wvh_eval(h,
        "document.body.style.cssText = 'margin:0;overflow:hidden';"
        "document.body.innerHTML = '<div style=\"height:200px;display:flex;flex-direction:column\">"
        "<div id=\"sc\" class=\"scroll\" style=\"flex:1;overflow-y:auto\"><div style=\"height:900px\"></div></div>"
        "<div class=\"dock\" style=\"height:60px;margin-top:-60px;position:relative;z-index:2\">"
        "<div class=\"col\" style=\"height:60px\"></div></div></div>';"
        "window.__scWheels = 0; document.getElementById('sc').addEventListener('wheel', () => window.__scWheels++); 'ok'",
        2000, &ok, on_msg, NULL);
    free(r);
    for (double end = now_s() + 0.1; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, 160, 175, 0); /* inside .dock > .col at bottom of 320x200 view */
    for (int i = 0; i < 6; i++) {
        input(h, ORB_WV_IN_SCROLL, 0, 200 * 120, 1);
        for (double end = now_s() + 0.04; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    }
    r = lean_ui_wvh_eval(h, "(() => { const s = document.getElementById('sc'); return (s.scrollHeight - s.clientHeight - s.scrollTop) + '|' + window.__scWheels; })()",
                         2000, &ok, on_msg, NULL);
    printf("     dock scroll gap|wheels: %s\n", r ? r : "(null)");
    double dock_gap = 999; int sc_wheels = 0;
    check(r && sscanf(r, "%lf|%d", &dock_gap, &sc_wheels) == 2 && dock_gap < 0.5 && sc_wheels > 0,
          "scrolling over floating .dock routes wheel + scrollTop to sibling .scroll all the way to bottom");
    free(r);

    /* Text selection regressions at fractional 1.6x scale (scale120 = 192):
     * 1) Starting on or dragging across inline .file-reference spans selects the exact text.
     * 2) Clicking Line 1 and immediately dragging 10 CSS px below on Line 2 never snaps onto Line 1.
     * 3) Right-click context-menu interception (0x111 down without 0x111 up) clears BUTTON3 so the next drag works. */
    uint32_t frac_sel[3] = {640, 320, 192};
    lean_ui_wvh_send(h, ORB_WV_RESIZE, frac_sel, sizeof frac_sel, NULL, 0);
    for (double end = now_s() + 0.15; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h,
        "document.body.style.cssText = 'margin:0;font:13px/20px sans-serif;user-select:text;-webkit-user-select:text';"
        "document.body.innerHTML = '<div style=\"padding:10px 20px\">"
        "<div id=\"l1\">UPPER_LINE_ALPHA_BETA</div>"
        "<div id=\"l2\"><span role=\"button\" tabindex=\"0\" class=\"file-reference\" style=\"display:inline;user-select:text;-webkit-user-select:text\"><code>orb/src/App.tsx</code></span> tail words</div>"
        "</div>';"
        "(() => { const a = document.getElementById('l1').getBoundingClientRect();"
        "const b = document.getElementById('l2').getBoundingClientRect();"
        "return Math.round(a.left + 6) + ',' + Math.round(a.bottom - 3) + ',' + Math.round(b.top + 7) + ',' + Math.round(b.left + 4) + ',' + Math.round(b.right - 4); })()",
        2000, &ok, on_msg, NULL);
    int sx0 = 0, sy1 = 0, sy2 = 0, sbx0 = 0, sbx1 = 0;
    if (r) sscanf(r, "%d,%d,%d,%d,%d", &sx0, &sy1, &sy2, &sbx0, &sbx1);
    free(r);
    /* Right-click down without matching up (LeanUI GPU context menu consumes the release). */
    input(h, ORB_WV_IN_MOVE, (int)(sx0 * 1.6), (int)(sy1 * 1.6), 0);
    input(h, ORB_WV_IN_BUTTON, (int)(sx0 * 1.6), (int)(sy1 * 1.6), 0x111 | 0x10000);
    for (double end = now_s() + 0.12; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    /* Left-click at bottom of Line 1 (sy1), then within 80 ms drag 10 CSS px below on Line 2 (sy2) starting inside .file-reference! */
    input(h, ORB_WV_IN_MOVE, (int)(sx0 * 1.6), (int)(sy1 * 1.6), 0);
    input(h, ORB_WV_IN_BUTTON, (int)(sx0 * 1.6), (int)(sy1 * 1.6), 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, (int)(sx0 * 1.6), (int)(sy1 * 1.6), 0x110);
    for (double end = now_s() + 0.06; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, (int)(sbx0 * 1.6), (int)(sy2 * 1.6), 0);
    input(h, ORB_WV_IN_BUTTON, (int)(sbx0 * 1.6), (int)(sy2 * 1.6), 0x110 | 0x10000);
    for (double end = now_s() + 0.03; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, (int)((sbx0 + 80) * 1.6), (int)(sy2 * 1.6), 0);
    for (double end = now_s() + 0.03; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, (int)(sbx1 * 1.6), (int)(sy2 * 1.6), 0);
    for (double end = now_s() + 0.03; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_BUTTON, (int)(sbx1 * 1.6), (int)(sy2 * 1.6), 0x110);
    for (double end = now_s() + 0.08; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.getSelection().toString()", 2000, &ok, on_msg, NULL);
    printf("     1.6x adjacent-line + file-reference selection after right-click: '%s'\n", r ? r : "(null)");
    check(r && strstr(r, "src/App.tsx") != NULL && strstr(r, "tail") != NULL && strstr(r, "UPPER_LINE") == NULL,
          "click-then-drag 10px below at 1.6x after right-click selects inline .file-reference on Line 2 without snapping to Line 1");
    free(r);

    /* Quick click then drag 7 CSS px right within 150 ms at 1.6x must NOT relocate press onto
     * previous click or turn the drag into text drag-and-drop; and orb_view_resize resets click history. */
    r = lean_ui_wvh_eval(h,
        "document.body.innerHTML = '<div style=\"padding:10px 20px;font:13px/20px monospace\">"
        "<span id=\"qa\" style=\"display:inline-block;min-width:8px\">A</span>"
        "<span id=\"qb\" style=\"display:inline-block;min-width:120px\">QUICK_DRAG_TARGET</span></div>';"
        "window.__dragged = 0; window.__lastMd = '';"
        "document.addEventListener('dragstart', () => window.__dragged++);"
        "document.addEventListener('mousedown', e => window.__lastMd = e.target.id + ':' + e.detail);"
        "(() => { const a = document.getElementById('qa').getBoundingClientRect();"
        "const b = document.getElementById('qb').getBoundingClientRect();"
        "return Math.round(a.left + 3) + ',' + Math.round(a.top + 8) + ',' + Math.round(b.left + 2) + ',' + Math.round(b.right - 2); })()",
        2000, &ok, on_msg, NULL);
    int qax = 0, qay = 0, qbx0 = 0, qbx1 = 0;
    if (r) sscanf(r, "%d,%d,%d,%d", &qax, &qay, &qbx0, &qbx1);
    free(r);
    input(h, ORB_WV_IN_MOVE, (int)(qax * 1.6), (int)(qay * 1.6), 0);
    input(h, ORB_WV_IN_BUTTON, (int)(qax * 1.6), (int)(qay * 1.6), 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, (int)(qax * 1.6), (int)(qay * 1.6), 0x110);
    for (double end = now_s() + 0.12; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, (int)(qbx0 * 1.6), (int)(qay * 1.6), 0);
    input(h, ORB_WV_IN_BUTTON, (int)(qbx0 * 1.6), (int)(qay * 1.6), 0x110 | 0x10000);
    for (double end = now_s() + 0.03; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, (int)(((qbx0 + qbx1) / 2) * 1.6), (int)(qay * 1.6), 0);
    for (double end = now_s() + 0.03; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, (int)(qbx1 * 1.6), (int)(qay * 1.6), 0);
    for (double end = now_s() + 0.03; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_BUTTON, (int)(qbx1 * 1.6), (int)(qay * 1.6), 0x110);
    for (double end = now_s() + 0.08; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.__lastMd + '|' + window.__dragged + '|' + window.getSelection().toString()", 2000, &ok, on_msg, NULL);
    printf("     1.6x quick click-then-drag: '%s'\n", r ? r : "(null)");
    check(r && strncmp(r, "qb:", 3) == 0 && strstr(r, "|0|") != NULL && strstr(r, "QUICK_DRAG_TARGET") != NULL,
          "quick click-then-drag 7px away at 1.6x lands on qb without relocating or triggering dragstart");
    free(r);

    /* Resize resets click history: click qa, resize by -10 device px, click qb within 120 ms -> detail=1 on qb. */
    input(h, ORB_WV_IN_MOVE, (int)(qax * 1.6), (int)(qay * 1.6), 0);
    input(h, ORB_WV_IN_BUTTON, (int)(qax * 1.6), (int)(qay * 1.6), 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, (int)(qax * 1.6), (int)(qay * 1.6), 0x110);
    uint32_t frac_sel2[3] = {630, 320, 192};
    lean_ui_wvh_send(h, ORB_WV_RESIZE, frac_sel2, sizeof frac_sel2, NULL, 0);
    for (double end = now_s() + 0.12; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, (int)(qbx0 * 1.6), (int)(qay * 1.6), 0);
    input(h, ORB_WV_IN_BUTTON, (int)(qbx0 * 1.6), (int)(qay * 1.6), 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, (int)(qbx0 * 1.6), (int)(qay * 1.6), 0x110);
    for (double end = now_s() + 0.08; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.__lastMd", 2000, &ok, on_msg, NULL);
    printf("     1.6x post-resize click: '%s'\n", r ? r : "(null)");
    check(r && strcmp(r, "qb:1") == 0, "orb_view_resize clears click history so post-resize click is detail=1 at cursor");
    free(r);

    /* At 1.6x, a stationary pointer must follow the visible account after scroll/reversal. */
    r = lean_ui_wvh_eval(h,
        "document.body.innerHTML='<div id=pane style=position:fixed;inset:0;overflow:auto></div>';"
        "for(let i=0;i<30;i++)pane.innerHTML+='<div class=row style=height:40px>'+i+'</div>'; 'ok'",
        2000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_MOVE, 64, 48, 0);
    for (double end = now_s() + 0.25; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    for (int step = 0; step < 2; step++) {
        input(h, ORB_WV_IN_SCROLL, 0, (step ? -120 : 120) * 64, 1);
        for (double end = now_s() + 0.25; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
        r = lean_ui_wvh_eval(h,
            "[document.querySelector('.row:hover')?.textContent,document.elementFromPoint(40,30)?.textContent].join(',')",
            2000, &ok, on_msg, NULL);
        printf("     hover and hit: %s\n", r ? r : "(null)");
        check(r && !strcmp(r, step ? "0,0" : "3,3"), "stationary hover matches the row under the pointer");
        free(r);
    }
    r = lean_ui_wvh_eval(h,
        "pane.innerHTML='<textarea id=edit style=width:180px;height:60px></textarea><div style=height:800px></div>';"
        "edit.value='long '.repeat(500);edit.scrollTop=0;pane.scrollTop=0;'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    for (int step = 0; step < 3; step++) {
        input(h, ORB_WV_IN_SCROLL, 0, 50 * 64, 1);
        for (double end = now_s() + 0.2; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
        r = lean_ui_wvh_eval(h, step == 0 ? "[pane.scrollTop,edit.scrollTop].join(',')" : "String(pane.scrollTop)",
                             2000, &ok, on_msg, NULL);
        printf("     editor scroll check: %s\n", r ? r : "(null)");
        check(r && !strcmp(r, step ? "0" : "0,50"), "editor scroll is applied once and never chains");
        free(r);
        r = lean_ui_wvh_eval(h, step ? "edit.value='short'" : "edit.scrollTop=1e6", 2000, &ok, on_msg, NULL);
        free(r);
    }

    /* #22: a contenteditable leaf can delegate overflow to a separate viewport.
     * Executable contract: one wheel at the hit child; only the nearest viewport
     * moves, clamped to its range. Cancellation and exhausted ranges never chain. */
    r = lean_ui_wvh_eval(h,
        "pane.innerHTML='<div class=cm-scroller id=viewport style=height:80px;overflow:auto>"
        "<div contenteditable=true><div id=line style=height:480px;width:800px>text</div></div></div>"
        "<div style=height:800px></div>';pane.scrollTop=0;window.hits=0;"
        "line.addEventListener('wheel',()=>hits++);'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    inbox[0] = 0;
    /* Separate frames so coalescing cannot hide discarded remainders on reversal.
     * Each pair advances half a pixel on each axis in opposite directions. */
    r = lean_ui_wvh_eval(h, "viewport.scrollLeft=viewport.scrollTop=20;"
                            "line.addEventListener('wheel',()=>post('partial:'+hits));'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    for (int i = 0; i < 4; i++) {
        int subpx = i % 2 ? -16 : 48;
        input(h, ORB_WV_IN_SCROLL, subpx, -subpx, 1);
        char marker[32];
        snprintf(marker, sizeof marker, "partial:%d\n", i + 1);
        check(wait_msg(h, marker, 2), "fractional wheel reached the editor separately");
    }
    r = lean_ui_wvh_eval(h, "[viewport.scrollLeft,viewport.scrollTop,pane.scrollTop].join(',')",
                          2000, &ok, on_msg, NULL);
    check(ok && r && !strcmp(r, "21,19,0"), "wheel reversal preserves signed subpixels on both axes");
    free(r);
    r = lean_ui_wvh_eval(h, "viewport.scrollLeft=viewport.scrollTop=hits=0;'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    const struct { int dx, dy; const char *setup, *expected; } wheels[] = {
        /* Expected: hit count, viewport x/y, outer pane y, editable y. */
        {0, 50, "", "1,0,50,0,0"},
        {0, -20, "", "2,0,30,0,0"},
        {40, 0, "", "3,40,30,0,0"},
        {0, 50, "line.addEventListener('wheel',e=>e.preventDefault(),{once:true,passive:false})", "4,40,30,0,0"},
        {0, 50, "viewport.scrollLeft=0;line.style.width='auto';viewport.scrollTop=1e6", "5,0,400,0,0"},
        {0, 50, "line.style.height='60px'", "6,0,0,0,0"},
        {0, 50, "viewport.className='';line.style.height='480px';"
                "line.parentElement.style.cssText='height:60px;overflow:auto'", "7,0,0,0,50"},
        /* #24: an X-only wrapper must not intercept Y, even on a diagonal.
         * Append wrapper X. Give the outer viewport spare X range to catch chaining. */
        {0, 50, "line.parentElement.style.cssText='';line.style.width='800px';"
                "viewport.style.width='160px';viewport.insertAdjacentHTML('afterbegin',"
                "'<div id=strip style=width:240px;overflow-x:auto;overflow-y:hidden></div>');"
                "strip.append(line.parentElement)", "8,0,50,0,0,0"},
        {40, 30, "", "9,0,80,0,0,40"},
        {40, 30, "strip.scrollLeft=1e6", "10,0,110,0,0,560"},
    };
    for (size_t i = 0; i < sizeof wheels / sizeof wheels[0]; i++) {
        if (*wheels[i].setup) {
            r = lean_ui_wvh_eval(h, wheels[i].setup, 2000, &ok, on_msg, NULL);
            free(r);
        }
        input(h, ORB_WV_IN_SCROLL, wheels[i].dx * 64, wheels[i].dy * 64, 1);
        for (double end = now_s() + 0.2; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
        r = lean_ui_wvh_eval(h, "[hits,viewport.scrollLeft,viewport.scrollTop,pane.scrollTop,line.parentElement.scrollTop]"
                             ".concat(window.strip?[strip.scrollLeft]:[]).join(',')",
                             2000, &ok, on_msg, NULL);
        printf("     editable wheel: %s (expected %s)\n", r ? r : "(null)", wheels[i].expected);
        check(r && !strcmp(r, wheels[i].expected), "editable viewport owns wheel without chaining to pane");
        free(r);
    }

    /* Wave 1 regressions (L1a/b/c, L7, Q-A, Q-B, Q-C) at 1.6x fractional scale (scale120 = 192):
     * 1) Ancestor `.cm-scroller` wheel listener sees `defaultPrevented == false` (not poisoned AT_TARGET).
     * 2) Inner `overflow-x:auto` code block inside `[contenteditable]` does not swallow vertical `dy`.
     * 3) Ultra-slow 20-SubPx (0.3125 px) frames with >=3px lateral drift & 190ms pauses reach bottom & top. */
    r = lean_ui_wvh_eval(h,
        "pane.innerHTML='<div class=cm-scroller id=cmv style=\"height:80px;overflow-y:auto\">"
        "<div contenteditable=\"plaintext-only\"><pre id=code style=\"overflow-x:auto;margin:0;height:200px;width:900px\">code</pre></div></div>';"
        "window.__ancSawCancel = -1;"
        "cmv.addEventListener('wheel', e => { window.__ancSawCancel = e.defaultPrevented ? 1 : 0; }, {once:true});"
        "'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_MOVE, 64, 48, 0);
    input(h, ORB_WV_IN_SCROLL, 0, 40 * 64, 1);
    for (double end = now_s() + 0.15; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.__ancSawCancel + ',' + Math.round(cmv.scrollTop)", 2000, &ok, on_msg, NULL);
    printf("     L1a/b ancestor bubble + inner overflow-x vertical scroll: %s\n", r ? r : "(null)");
    check(r && !strcmp(r, "0,40"), "ancestor .cm-scroller sees unprevented wheel and inner overflow-x block scrolls vertically");
    free(r);

    /* L1c: slow 20-SubPx (0.3125 px) trackpad scroll with lateral jitter + pause reaches exact bottom (120) and top (0). */
    r = lean_ui_wvh_eval(h, "cmv.scrollTop = 0; 'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    for (int i = 0; i < 420; i++) {
        input(h, ORB_WV_IN_MOVE, 64 + (i % 2 ? 6 : 0), 48, 0); /* 6 dev px = 3.75 CSS px lateral drift */
        input(h, ORB_WV_IN_SCROLL, 0, 20, 1); /* 20/64 = 0.3125 logical px */
        if (i == 200) {
            for (double end = now_s() + 0.20; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
        } else if (i % 16 == 0) {
            lean_ui_wvh_pump(h, 2, on_msg, NULL); take_any(h);
        }
    }
    for (double end = now_s() + 0.20; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(cmv.scrollHeight - cmv.clientHeight - cmv.scrollTop))", 2000, &ok, on_msg, NULL);
    printf("     L1c slow subpixel bottom gap: %s\n", r ? r : "(null)");
    check(r && !strcmp(r, "0"), "slow subpixel scroll with lateral jitter and >180ms pause reaches exact bottom");
    free(r);
    for (int i = 0; i < 420; i++) {
        input(h, ORB_WV_IN_MOVE, 64 + (i % 2 ? 6 : 0), 48, 0);
        input(h, ORB_WV_IN_SCROLL, 0, -20, 1);
        if (i % 16 == 0) { lean_ui_wvh_pump(h, 2, on_msg, NULL); take_any(h); }
    }
    for (double end = now_s() + 0.20; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "String(Math.round(cmv.scrollTop))", 2000, &ok, on_msg, NULL);
    check(r && !strcmp(r, "0"), "slow subpixel upward scroll with lateral jitter returns all the way to top (0)");
    free(r);

    /* L7 + Q-A + Q-B + Q-C: 1-char narrow 'i' drag (~3.5 dev px at 1.6x), button modifier mask,
     * distant click multi-click reset (1,1,2 not 1,1,3), and mid-press resize button clear. */
    r = lean_ui_wvh_eval(h,
        "document.body.innerHTML='<span id=ni style=\"position:absolute;left:100.375px;top:50px;"
        "font:16px monospace;transform-origin:left top;user-select:text\">i</span>"
        "<span style=\"position:absolute;left:220px;top:50px\">WORD_TARGET</span>';"
        "window.__btns=[]; window.__details=[];"
        "document.addEventListener('mousedown', e => { window.__btns.push('d'+e.buttons); window.__details.push(e.detail); });"
        "document.addEventListener('mouseup', e => window.__btns.push('u'+e.buttons));"
        "(() => { const letter = document.getElementById('ni');"
        "letter.style.transform='scaleX('+((3.5/1.6)/letter.getBoundingClientRect().width)+')';"
        "const left=document.caretRangeFromPoint(161/1.6,82/1.6);"
        "const right=document.caretRangeFromPoint(164/1.6,84/1.6);"
        "return left.startContainer===letter.firstChild && left.startOffset===0 &&"
        "right.startContainer===letter.firstChild && right.startOffset===1; })()",
        2000, &ok, on_msg, NULL);
    check(ok && r && !strcmp(r, "true"), "L7 fixture brackets both insertion stops of the 3.5-device-pixel glyph");
    free(r);
    const int ix0 = 161, ix1 = 164, iy0 = 82, iy1 = 84, fx0 = 360;
    input(h, ORB_WV_IN_MOVE, ix0, iy0, 0);
    input(h, ORB_WV_IN_BUTTON, ix0, iy0, 0x110 | 0x10000);
    for (double end = now_s() + 0.065; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, ix1, iy1, 0);
    for (double end = now_s() + 0.03; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_BUTTON, ix1, iy1, 0x110);
    for (double end = now_s() + 0.08; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.getSelection().toString() + '|' + window.__btns.join(',')", 2000, &ok, on_msg, NULL);
    printf("     L7+QA narrow 'i' drag & buttons: %s (dx=%d, dy=%d dev px)\n", r ? r : "(null)", ix1 - ix0, iy1 - iy0);
    check(ok && r && !strcmp(r, "i|d1,u0"), "sub-4-device-pixel drag selects 'i' at 1.6x and sets buttons=1 on down / 0 on up");
    free(r);

    /* Q-B: click A (ix0) -> rapid distant B (fx0) -> rapid near B (fx0 + 2) -> details are 1,1,2 (never 3). */
    r = lean_ui_wvh_eval(h, "window.__details = []; 'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    for (double end = now_s() + 0.45; now_s() < end;) lean_ui_wvh_pump(h, 20, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_BUTTON, ix0, iy0, 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, ix0, iy0, 0x110);
    input(h, ORB_WV_IN_BUTTON, fx0, iy0, 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, fx0, iy0, 0x110);
    input(h, ORB_WV_IN_BUTTON, fx0 + 2, iy0, 0x110 | 0x10000);
    input(h, ORB_WV_IN_BUTTON, fx0 + 2, iy0, 0x110);
    for (double end = now_s() + 0.08; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.__details.join(',')", 2000, &ok, on_msg, NULL);
    printf("     QB A->far B->near B details: %s\n", r ? r : "(null)");
    check(r && !strcmp(r, "1,1,2"), "distant click resets multi-click sequence so second click at B is detail=2 (not false triple-click 3)");
    free(r);

    /* Q-C: resize while button 1 is pressed clears held button bit on subsequent moves. */
    inbox[0] = 0;
    r = lean_ui_wvh_eval(h, "document.addEventListener('mousedown', e => post('before-resize:'+e.buttons), {once:true}); 'ok'",
                          2000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_BUTTON, fx0, iy0, 0x110 | 0x10000);
    check(wait_msg(h, "before-resize:1\n", 2), "primary press reached the page before resize");
    uint32_t frac_qc[3] = {632, 320, 192};
    lean_ui_wvh_send(h, ORB_WV_RESIZE, frac_qc, sizeof frac_qc, NULL, 0);
    /* Match only the new location (370 / 1.6). A resize-triggered hover at
     * the previous coordinates must not satisfy the button-state assertion. */
    r = lean_ui_wvh_eval(h, "document.addEventListener('mousemove', e => {"
                            "if(e.clientX===231) post('after-resize:'+e.buttons)});'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_MOVE, fx0 + 10, iy0, 0);
    check(wait_msg(h, "after-resize:0\n", 2), "orb_view_resize clears held pointer_buttons so post-resize move has buttons=0");

    /* 1.6x zoom scroll-up composited pixel paint + wheel-during-drag selection extension + focus-loss release:
     * - Scrolling up from the bottom of a tall overflow-y:auto container at 1.6x must keep composited pixels lit
     *   (catching WebKit 2.54's native Element.prototype.scrollBy 1.6x GraphicsLayer desync).
     * - Scrolling while BUTTON1 is held must extend window.getSelection() across newly scrolled lines.
     * - ORB_WV_IN_FOCUS(0) while BUTTON1 is held must emit WPE_EVENT_POINTER_UP so moving after refocus
     *   never drags a phantom selection in WebKit::EventHandler. */
    r = lean_ui_wvh_eval(h,
        "document.body.style.cssText='margin:0;background:#000';"
        "document.body.innerHTML='<div id=zsc style=\"position:fixed;inset:0;overflow-y:auto;contain:layout paint;"
        "background:#000;color:#fff;font:16px/24px monospace;user-select:text;-webkit-user-select:text\"></div>';"
        "zsc.innerHTML=Array.from({length:160},(_,i)=>'<div style=\"background:#fff;color:#000\">ROW_'+i+'_SELECTABLE</div>').join('');"
        "zsc.scrollTop=zsc.scrollHeight;'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    for (double end = now_s() + 0.15; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, 80, 60, 0);
    for (int i = 0; i < 8; i++) {
        input(h, ORB_WV_IN_SCROLL, 0, -320 * 64, 1);
        for (double end = now_s() + 0.04; now_s() < end;) lean_ui_wvh_pump(h, 10, on_msg, NULL), take_any(h);
    }
    for (double end = now_s() + 0.20; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    int lit_px = 0;
    if (rgba && fw >= 200 && fh >= 160) {
        for (uint32_t py = 20; py < 140; py += 4)
            for (uint32_t px = 20; px < 180; px += 4) {
                size_t off = ((size_t)py * fw + px) * 4;
                if (rgba[off] > 180 && rgba[off + 1] > 180 && rgba[off + 2] > 180) lit_px++;
            }
    }
    check(lit_px > 200, "1.6x upward wheel scroll keeps composited pixels painted (no scrollBy zoom blanking)");

    r = lean_ui_wvh_eval(h,
        "(function(){"
        "if(Element.prototype.scrollBy.__orbSubpixelScrollSafe!==true)return 'flag';"
        "zsc.scrollTo(0,0);"
        "var a=zsc.scrollTop;"
        "for(var i=0;i<5;i++)zsc.scrollBy(0,0.4);"
        "var adv=zsc.scrollTop-a;"
        "if(!(adv>=2))return 'adv:'+adv;"
        "zsc.scrollBy(0,0.9);"
        "zsc.scrollTo(0,10);"
        "if(zsc.scrollTop!==10)return 'top:'+zsc.scrollTop;"
        "zsc.scrollBy(0,0.4);"
        "if(!(zsc.scrollTop===10||(zsc.scrollTop>10&&zsc.scrollTop<11)))return 'rem:'+zsc.scrollTop;"
        "zsc.scrollTo(0,0);zsc.style.overflow='clip';"
        "for(var j=0;j<10;j++)zsc.scrollBy(0,100);"
        "zsc.style.overflow='auto';zsc.scrollBy(0,1);"
        "if(!(zsc.scrollTop>=0.9&&zsc.scrollTop<=1.5))return 'debt:'+zsc.scrollTop;"
        "return 'ok';})()",
        2000, &ok, on_msg, NULL);
    printf("     subpixel scrollBy/scrollTo: %s\n", r ? r : "(null)");
    check(ok && r && !strcmp(r, "ok"),
          "scrollBy conserves 5x0.4 remainders (>=2px) and scrollTo(0,10) sets scrollTop 10 and clears them");
    free(r);

    r = lean_ui_wvh_eval(h, "zsc.scrollTop=0;window.getSelection().removeAllRanges();'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    for (double end = now_s() + 0.10; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_MOVE, 2, 16, 0);
    input(h, ORB_WV_IN_BUTTON, 2, 16, 0x110 | 0x10000);
    input(h, ORB_WV_IN_MOVE, 96, 16, 0);
    for (double end = now_s() + 0.08; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    input(h, ORB_WV_IN_SCROLL, 0, 120 * 64, 1);
    for (double end = now_s() + 0.20; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.getSelection().toString()", 2000, &ok, on_msg, NULL);
    check(r && strstr(r, "ROW_0_") != NULL && strstr(r, "ROW_3_") != NULL,
          "wheel scroll while BUTTON1 is held extends active WebKit selection across scrolled rows");
    free(r);

    /* Focus-out while BUTTON1 is still held must release WebKit's internal mouse press. */
    input(h, ORB_WV_IN_FOCUS, 0, 0, 0);
    input(h, ORB_WV_IN_FOCUS, 1, 0, 0);
    r = lean_ui_wvh_eval(h, "window.getSelection().removeAllRanges();'ok'", 2000, &ok, on_msg, NULL);
    free(r);
    input(h, ORB_WV_IN_MOVE, 200, 120, 0);
    for (double end = now_s() + 0.10; now_s() < end;) lean_ui_wvh_pump(h, 15, on_msg, NULL), take_any(h);
    r = lean_ui_wvh_eval(h, "window.getSelection().toString()", 2000, &ok, on_msg, NULL);
    check(r && strcmp(r, "") == 0, "focus loss releases held BUTTON1 in WebKit so post-refocus motion never phantom-selects");
    free(r);

    inbox[0] = '\0';
    static const char qpage[] =
        "<!doctype html><script>window.__orbReceive=m=>window.webkit.messageHandlers.orbNative.postMessage('queued:'+m)</script>";
    static const char qmsg[] = "restore-draft:unsaved";
    lean_ui_wvh_send(h, ORB_WV_LOAD_HTML, qpage, strlen(qpage), NULL, 0);
    lean_ui_wvh_send(h, ORB_WV_POST_MESSAGE, qmsg, strlen(qmsg), NULL, 0);
    check(wait_msg(h, "queued:restore-draft:unsaved\n", 10) && wait_msg(h, "{\"command\":\"__leanui_loaded\"}", 10),
          "ORB_WV_POST_MESSAGE sent immediately after ORB_WV_LOAD_HTML queues until document load finishes");

    inbox[0] = '\0';
    lean_ui_wvh_send(h, ORB_WV_LOAD_HTML, page, strlen(page), NULL, 0);
    check(wait_msg(h, "{\"command\":\"__leanui_loaded\"}", 10), "reloading the page emits __leanui_loaded again");

    test_crash_recovery(h);
    test_kinetic_brake_and_inline_html_crash(h);

    if (argc > 1 && rgba) {
        FILE *f = fopen(argv[1], "wb");
        if (f) {
            fprintf(f, "P6\n%u %u\n255\n", fw, fh);
            for (size_t i = 0; i < (size_t)fw * fh; i++) fwrite(rgba + i * 4, 1, 3, f);
            fclose(f);
        }
    }
    lean_ui_wvh_close(h);
    printf("     frames %u (DMA-BUF %u, of which %u tiled)\n", frames, dmabuf_frames, opaque_frames);
    printf("%s (%d failures)\n", failures ? "FAILED" : "PASSED", failures);
    return failures ? 1 : 0;
}
