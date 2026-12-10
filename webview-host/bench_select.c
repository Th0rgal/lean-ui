/* Drag-selection latency bench for orb-webview-host, with no compositor.
 *
 * Loads a URL, optionally runs a setup script, then replays a mouse drag the way LeanUI's loop
 * does: one pointer move per simulated vblank (`--vsync-ms`, default 16.7), taking the newest
 * frame each tick and releasing DMA-BUFs two ticks later. For every move it records how long
 * until the first frame rendered after it arrives (input -> frame latency) and how many vblanks
 * that took.
 *   LEANUI_WEBVIEW_HOST=... bench-webview-select URL [--setup JS] [--moves N] [--vsync-ms F]
 *     [--size WxH] [--x0 X --y0 Y --dx DX --dy DY] [--wait-msg NEEDLE] */
#define _GNU_SOURCE
#include "lean_ui_webview_ipc.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static char inbox[1 << 16];

static void on_msg(void *ctx, const char *msg, size_t n) {
    (void)ctx;
    size_t len = strlen(inbox);
    if (len + n + 2 >= sizeof inbox) len = 0, inbox[0] = '\0';
    memcpy(inbox + len, msg, n);
    inbox[len + n] = '\n';
    inbox[len + n + 1] = '\0';
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec / 1e6;
}

static uint8_t *rgba;
static size_t cap;
static uint32_t fw, fh, frames;
static uint32_t held[2]; /* DMA-BUF ids taken one and two ticks ago */

/* LeanUI's consumer: take the newest frame, release the one taken two ticks earlier. */
static int take(LeanUiWvHost *h) {
    LeanUiWvFrame f;
    if (lean_ui_wvh_take_frame(h, &rgba, &cap, &fw, &fh)) return frames++, 1;
    if (!lean_ui_wvh_take_dmabuf(h, &f)) return 0;
    if (held[1]) lean_ui_wvh_release_id(h, held[1]);
    held[1] = held[0], held[0] = f.dmabuf.id;
    fw = f.dmabuf.width, fh = f.dmabuf.height;
    frames++;
    return 1;
}

static void retire_tick(LeanUiWvHost *h) {
    /* A tick without a new frame still ages the held ones (LeanUI's `framesRendered >= stamp + 2`). */
    if (held[1]) lean_ui_wvh_release_id(h, held[1]);
    held[1] = held[0], held[0] = 0;
}

static void input(LeanUiWvHost *h, uint32_t kind, int32_t a, int32_t b, uint32_t c) {
    uint32_t ev[5] = {kind, (uint32_t)a, (uint32_t)b, c, 0};
    lean_ui_wvh_send(h, ORB_WV_INPUT, ev, sizeof ev, NULL, 0);
}

static void pump_for(LeanUiWvHost *h, double ms) {
    for (double end = now_ms() + ms; now_ms() < end;) {
        lean_ui_wvh_pump(h, 5, on_msg, NULL);
        if (!take(h)) retire_tick(h);
    }
}

static int cmp(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
    if (argc < 2) return fprintf(stderr, "usage: %s URL [options]\n", argv[0]), 2;
    const char *url = argv[1], *setup = NULL, *wait_needle = NULL;
    int moves = 120, x0 = 80, y0 = 60, dx = 5, dy = 4;
    unsigned w = 1060, ht = 800;
    double vsync = 16.7;
    for (int i = 2; i + 1 < argc; i += 2) {
        const char *k = argv[i], *v = argv[i + 1];
        if (!strcmp(k, "--setup")) setup = v;
        else if (!strcmp(k, "--moves")) moves = atoi(v);
        else if (!strcmp(k, "--vsync-ms")) vsync = atof(v);
        else if (!strcmp(k, "--size")) sscanf(v, "%ux%u", &w, &ht);
        else if (!strcmp(k, "--x0")) x0 = atoi(v);
        else if (!strcmp(k, "--y0")) y0 = atoi(v);
        else if (!strcmp(k, "--dx")) dx = atoi(v);
        else if (!strcmp(k, "--dy")) dy = atoi(v);
        else if (!strcmp(k, "--wait-msg")) wait_needle = v;
    }
    LeanUiWvHost *h = lean_ui_wvh_spawn(w, ht, 120, ORB_WV_CAP_DMABUF);
    if (!h) return fprintf(stderr, "spawn failed\n"), 1;
    lean_ui_wvh_send(h, ORB_WV_LOAD_URI, url, strlen(url), NULL, 0);
    for (double end = now_ms() + 30000; now_ms() < end && !strstr(inbox, "__leanui_loaded");) pump_for(h, 20);
    pump_for(h, 1500);
    if (setup) {
        int ok = 0;
        char *r = lean_ui_wvh_eval(h, setup, 10000, &ok, on_msg, NULL);
        printf("setup: %s %s\n", ok ? "ok" : "error", r ? r : "(timeout)");
        free(r);
    }
    if (wait_needle)
        for (double end = now_ms() + 10000; now_ms() < end && !strstr(inbox, wait_needle);) pump_for(h, 20);
    pump_for(h, 1000);

    /* Idle: no input at all for one second. A still page should send (almost) no frames. */
    if (getenv("BENCH_IDLE_DELAY_MS")) pump_for(h, atof(getenv("BENCH_IDLE_DELAY_MS")));
    {
        uint32_t f0 = frames;
        double t = now_ms();
        while (now_ms() - t < 1000) { lean_ui_wvh_pump(h, 1, on_msg, NULL); if (take(h)) retire_tick(h); }
        printf("{\"idle_frames_per_s\":%u}\n", frames - f0);
    }
    double *lat = calloc((size_t)moves, sizeof *lat);
    int *ticks = calloc((size_t)moves, sizeof *ticks);
    int x = x0, y = y0, missed = 0;
    input(h, ORB_WV_IN_MOVE, x, y, 0);
    pump_for(h, 100);
    input(h, ORB_WV_IN_BUTTON, x, y, 0x110 | 0x10000);
    pump_for(h, 100);
    uint32_t frames0 = frames;
    double t_start = now_ms();
    for (int i = 0; i < moves; i++) {
        x += dx, y += dy;
        double t0 = now_ms();
        input(h, ORB_WV_IN_MOVE, x, y, 0x100 /* BUTTON1 held */);
        uint32_t f0 = frames;
        double next_tick = t0 + vsync;
        int k = 0;
        lat[i] = -1;
        /* Vblank-paced consumer: at most one frame taken per tick, like LeanUI. */
        for (; k < 6 && lat[i] < 0; k++) {
            while (now_ms() < next_tick) lean_ui_wvh_pump(h, 1, on_msg, NULL);
            lean_ui_wvh_pump(h, 0, on_msg, NULL);
            if (take(h)) { if (frames > f0) lat[i] = now_ms() - t0; }
            else retire_tick(h);
            next_tick += vsync;
        }
        ticks[i] = k;
        if (lat[i] < 0) missed++, lat[i] = 1e9; /* no frame: nothing changed on screen */
    }
    /* Free-running phase: a 125 Hz mouse, frames taken as soon as they arrive. Reports the
     * frame interval the user sees while dragging. */
    double *gap = calloc(4096, sizeof *gap);
    int ngap = 0;
    double last_frame = now_ms(), next_move = now_ms();
    for (double end = now_ms() + 2000; now_ms() < end;) {
        if (now_ms() >= next_move) {
            x += dx > 0 ? -dx : dx, y -= dy;
            input(h, ORB_WV_IN_MOVE, x, y, 0x100);
            next_move += 8;
        }
        lean_ui_wvh_pump(h, 1, on_msg, NULL);
        if (take(h)) {
            double t = now_ms();
            if (ngap < 4096) gap[ngap++] = t - last_frame;
            last_frame = t;
            retire_tick(h);
        }
    }
    qsort(gap, (size_t)ngap, sizeof *gap, cmp);
    printf("{\"free_frames\":%d,\"gap_p50\":%.1f,\"gap_p90\":%.1f,\"gap_max\":%.1f}\n", ngap,
           ngap ? gap[ngap / 2] : 0, ngap ? gap[ngap * 9 / 10] : 0, ngap ? gap[ngap - 1] : 0);
    input(h, ORB_WV_IN_BUTTON, x, y, 0x110);
    double total = now_ms() - t_start;
    int ok = 0;
    char *sel = lean_ui_wvh_eval(h, "String((window.getSelection()?.toString()||'').length)", 5000, &ok, on_msg, NULL);
    qsort(lat, (size_t)moves, sizeof *lat, cmp);
    int got = moves - missed; /* percentiles over moves that produced a frame */
    if (got < 1) got = 1;
    int t1 = 0, t2 = 0, t3 = 0;
    for (int i = 0; i < moves; i++) t1 += ticks[i] <= 1, t2 += ticks[i] == 2, t3 += ticks[i] >= 3;
    printf("{\"moves\":%d,\"frames\":%u,\"total_ms\":%.0f,\"lat_p50\":%.1f,\"lat_p90\":%.1f,\"lat_max\":%.1f,"
           "\"ticks1\":%d,\"ticks2\":%d,\"ticks3plus\":%d,\"missed\":%d,\"sel\":%s,\"frame\":\"%ux%u\"}\n",
           moves, frames - frames0, total, lat[got / 2], lat[got * 9 / 10], lat[got - 1], t1, t2, t3, missed,
           sel ? sel : "null", fw, fh);
    free(sel);
    lean_ui_wvh_close(h);
    return 0;
}
