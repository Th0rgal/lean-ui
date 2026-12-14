#include "lean_ui_webview_ipc.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint8_t *pixels;
static size_t capacity;
static int loaded, failures;
enum { scroll_subpixel = 1u, scroll_subpixel_finger = scroll_subpixel | 2u };

static void on_message(void *context, const char *message, size_t length) {
    (void)context;
    static const char mark[] = "{\"command\":\"__leanui_loaded\"}";
    if (length == sizeof mark - 1 && !memcmp(message, mark, length)) loaded = 1;
}

static void infra(const char *message) {
    fprintf(stderr, "infrastructure: %s\n", message);
    exit(2);
}

static double now(void) {
    struct timespec time;
    clock_gettime(CLOCK_MONOTONIC, &time);
    return time.tv_sec + time.tv_nsec / 1e9;
}

static void pump(LeanUiWvHost *host, double seconds) {
    const double deadline = now() + seconds;
    do {
        uint32_t width, height;
        if (lean_ui_wvh_pump(host, 5, on_message, NULL) < 0) infra("host disconnected");
        lean_ui_wvh_take_frame(host, &pixels, &capacity, &width, &height);
    } while (now() < deadline);
}

static char *evaluate(LeanUiWvHost *host, const char *script) {
    int ok = 0;
    char *result = lean_ui_wvh_eval(host, script, 4000, &ok, on_message, NULL);
    if (!ok || !result) {
        if (result) fprintf(stderr, "%s\n", result);
        infra(script);
    }
    return result;
}

static void send_input(LeanUiWvHost *host, uint32_t kind, int32_t x, int32_t y, uint32_t flags) {
    uint32_t arguments[5] = {kind, (uint32_t)x, (uint32_t)y, flags, 0};
    if (lean_ui_wvh_send(host, ORB_WV_INPUT, arguments, sizeof arguments, NULL, 0))
        infra("input send failed");
}

static void check(LeanUiWvHost *host, const char *name, const char *script, const char *expected) {
    char *observed = evaluate(host, script);
    int ok = !strcmp(observed, expected);
    printf("%s %s observed=%s expected=%s\n", ok ? "PASS" : "RED", name, observed, expected);
    failures += !ok;
    free(observed);
}

static void subpixel_sequence(LeanUiWvHost *host, int move, double gap) {
    free(evaluate(host, "pane.scrollTop=0; delete window.__orbWpeScrollCache; 'ok'"));
    for (int step = 0; step < 3; step++) {
        send_input(host, ORB_WV_IN_MOVE, 64 + (move && step % 2 ? 4 : 0), 64, 0);
        send_input(host, ORB_WV_IN_SCROLL, 0, 24, scroll_subpixel_finger);
        pump(host, gap);
    }
}

int main(void) {
    LeanUiWvHost *host = lean_ui_wvh_spawn(640, 320, 192, 0);
    if (!host) infra("WPE 2.54 host handshake failed");
    static const char page[] = "<!doctype html><meta charset=utf-8><style>body{margin:0}"
        ".cm-scroller{width:300px;height:120px;overflow:auto}"
        ".cm-content{height:1000px}#letter{position:absolute;left:100.375px;top:150px;"
        "font:16px monospace;transform-origin:left top;user-select:text}</style>"
        "<div id=pane class=cm-scroller><div class=cm-content contenteditable=true>"
        "<div>editable viewport</div></div></div><span id=letter>i</span>";
    if (lean_ui_wvh_send(host, ORB_WV_LOAD_HTML, page, sizeof page - 1, NULL, 0))
        infra("load failed");
    for (double end = now() + 10; !loaded && now() < end;) pump(host, 0.02);
    if (!loaded) infra("load finished event missing");

    free(evaluate(host, "window.handled=0; window.onWheel=e=>{if(e.defaultPrevented)return;"
                        "e.preventDefault(); handled++; pane.scrollTop+=12};"
                        "pane.addEventListener('wheel',onWheel,{passive:false}); 'ok'"));
    send_input(host, ORB_WV_IN_MOVE, 64, 64, 0);
    send_input(host, ORB_WV_IN_SCROLL, 0, 384, scroll_subpixel);
    pump(host, 0.08);
    check(host, "L1-bubble", "[handled,pane.scrollTop].join(',')", "1,12");
    free(evaluate(host, "pane.removeEventListener('wheel',onWheel); 'ok'"));
    subpixel_sequence(host, 0, 0.055);
    char *control = evaluate(host, "String(pane.scrollTop)");
    if (strcmp(control, "1")) infra("three stationary 0.375px deltas did not accumulate to 1px");
    printf("CONTROL L1-stationary observed=%s\n", control);
    free(control);
    subpixel_sequence(host, 1, 0.055);
    check(host, "L1-remainder-motion", "String(pane.scrollTop)", "1");
    subpixel_sequence(host, 0, 0.22);
    check(host, "L1-remainder-idle", "String(pane.scrollTop)", "1");

    free(evaluate(host, "letter.style.transform='scaleX('+((3.5/1.6)/letter.getBoundingClientRect().width)+')';"
                        "window.events=[]; for (const kind of ['pointerdown','pointermove','pointerup','mousedown','mousemove','mouseup'])"
                        "document.addEventListener(kind,e=>events.push([kind,e.clientX,e.clientY,e.buttons,e.target.id])); 'ok'"));
    control = evaluate(host, "const geometry=letter.getBoundingClientRect();"
                             "const left=document.caretRangeFromPoint(100.625,151.25);"
                             "const right=document.caretRangeFromPoint(102.5,152.5);"
                             "[Math.round(geometry.width*1.6*100)/100,"
        "document.elementFromPoint(102.5,152.5)===letter,"
                             "left.startContainer===letter.firstChild,left.startOffset,"
                             "right.startContainer===letter.firstChild,right.startOffset].join(',')");
    if (strcmp(control, "3.5,true,true,0,true,1")) {
        fprintf(stderr, "selection calibration: %s\n", control);
        infra("points did not bracket both insertion stops of the 3.5-device-px i");
    }
    printf("CONTROL L7-glyph-width-and-stop-offsets observed=%s drag=hypot(3,2)\n", control);
    free(control);
    send_input(host, ORB_WV_IN_MOVE, 161, 242, 0);
    pump(host, 0.04);
    free(evaluate(host, "events.length=0; getSelection().removeAllRanges(); 'ok'"));
    send_input(host, ORB_WV_IN_BUTTON, 161, 242, 0x10110);
    pump(host, 0.065);
    send_input(host, ORB_WV_IN_MOVE, 164, 244, 0);
    pump(host, 0.04);
    send_input(host, ORB_WV_IN_BUTTON, 164, 244, 0x110);
    pump(host, 0.08);
    check(host, "L7-selection", "getSelection().toString()", "i");
    check(host, "L7-release-position", "String(events.findLast(event=>event[0]==='mouseup')[1])", "102");
    control = evaluate(host, "JSON.stringify(events)");
    printf("TRACE L7 %s\n", control);
    free(control);
    pump(host, 0.45);
    send_input(host, ORB_WV_IN_MOVE, 161, 242, 0);
    pump(host, 0.05);
    free(evaluate(host, "events.length=0; getSelection().removeAllRanges(); 'ok'"));
    send_input(host, ORB_WV_IN_BUTTON, 161, 242, 0x10110);
    pump(host, 0.05);
    send_input(host, ORB_WV_IN_MOVE, 164, 249, 0);
    pump(host, 0.05);
    send_input(host, ORB_WV_IN_BUTTON, 164, 249, 0x110);
    pump(host, 0.15);
    control = evaluate(host, "JSON.stringify(events)");
    printf("CONTROL L7-above-deadzone %s\n", control);
    if (!strstr(control, "[\"mouseup\",102,155,")) infra("above-deadzone release did not stay at its endpoint");
    free(control);
    lean_ui_wvh_close(host);
    free(pixels);
    return failures ? 1 : 0;
}
