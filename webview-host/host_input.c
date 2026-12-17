/* Input from LeanUI (ORB_WV_INPUT) turned into WPEPlatform events on the view. */
#include "host.h"
#include <math.h>

static guint wpe_button(uint32_t b) {
    switch (b) {
    case 0x110: return WPE_BUTTON_PRIMARY; /* evdev BTN_LEFT */
    case 0x111: return WPE_BUTTON_SECONDARY;
    case 0x112: return WPE_BUTTON_MIDDLE;
    default: return b ? b : WPE_BUTTON_PRIMARY;
    }
}

/* Last pointer position (WPE logical px), kinetic-brake tap state, and held button modifier bits. */
static double pointer_x, pointer_y, press_x, press_y, last_click_x, last_click_y;
static guint32 press_ms, last_click_ms, last_click_btn, last_click_count;
static int kinetic_brake_active;
static WPEModifiers pointer_buttons, pointer_mods;
static int pointer_known;

/* Scripted scrolling bypasses WebKit's native wheel hit test. Re-hit-test at
 * the current logical position: when no buttons are held this refreshes `:hover`;
 * when primary button 1 is held, this extends WebKit's active drag selection
 * across the newly scrolled content without requiring extra pointer motion. */
static void refresh_pointer_after_scroll(void) {
    if (!pointer_known || !orb_host.view) return;
    if (pointer_buttons) {
        if (!(pointer_buttons & WPE_MODIFIER_POINTER_BUTTON1)) return;
        last_click_count = 0;
    }
    WPEEvent *move = wpe_event_pointer_move_new(WPE_EVENT_POINTER_MOVE, orb_host.view,
        WPE_INPUT_SOURCE_MOUSE, (guint32)(g_get_monotonic_time() / 1000),
        pointer_mods | pointer_buttons, pointer_x, pointer_y, 0, 0);
    wpe_view_event(orb_host.view, move);
    wpe_event_unref(move);
}

static void release_button_bit(WPEModifiers bit, guint btn, guint32 t) {
    if (!(pointer_buttons & bit)) return;
    pointer_buttons &= ~bit;
    WPEModifiers ev_mods = pointer_mods | pointer_buttons;
    if (orb_host.view) {
        WPEEvent *up = wpe_event_pointer_button_new(WPE_EVENT_POINTER_UP, orb_host.view,
            WPE_INPUT_SOURCE_MOUSE, t, ev_mods, btn, pointer_x, pointer_y, 0);
        wpe_view_event(orb_host.view, up);
        wpe_event_unref(up);
    }
}

/* Release any held pointer buttons in both host state and WebKit EventHandler so
 * focus loss or resize mid-drag never wedges WebKit in phantom drag-selection mode. */
static void release_held_buttons(void) {
    guint32 t = (guint32)(g_get_monotonic_time() / 1000);
    release_button_bit(WPE_MODIFIER_POINTER_BUTTON1, WPE_BUTTON_PRIMARY, t);
    release_button_bit(WPE_MODIFIER_POINTER_BUTTON2, WPE_BUTTON_MIDDLE, t);
    release_button_bit(WPE_MODIFIER_POINTER_BUTTON3, WPE_BUTTON_SECONDARY, t);
    pointer_buttons = 0;
}

void orb_input_release_secondary(void) {
    release_button_bit(WPE_MODIFIER_POINTER_BUTTON3, WPE_BUTTON_SECONDARY,
                       (guint32)(g_get_monotonic_time() / 1000));
}

/* Coalesce high-frequency touchpad scroll events so at most one JS scroll dispatch is in flight
 * at a time; queued deltas accumulate without loss and flush immediately on completion.
 * Sliding 110 ms velocity window with lift-off deceleration trimming + supra-linear flick
 * acceleration + chained-flick momentum stacking + 125 Hz exponential coasting (tau = 380 ms)
 * with sub-pixel JS remainder accumulation on wl_pointer.axis_stop (or 32 ms fallback). */
static int scroll_inflight, scroll_coasting, scroll_explicit_stop;
static double scroll_dx, scroll_dy;
static guint32 scroll_mods;
static double kinetic_vx, kinetic_vy;           /* logical px / ms */
static double prev_kinetic_vx, prev_kinetic_vy; /* saved coast velocity for chained-flick stacking */
static gint64 scroll_last_us, kinetic_last_us, prev_kinetic_us;
static guint kinetic_timer_id;
static struct { gint64 t; double dx, dy; } sring[16];
static int sring_n, sring_head;

static int scroll_trace_enabled(void) {
    static int cached = -1;
    if (cached < 0) {
        const char *e = g_getenv("ORB_SCROLL_TRACE");
        cached = (e && e[0] && e[0] != '0') ? 1 : 0;
    }
    return cached;
}

static void clear_sring(void) { sring_n = sring_head = 0; }

static void push_sring(gint64 t, double dx, double dy) {
    sring[sring_head].t = t; sring[sring_head].dx = dx; sring[sring_head].dy = dy;
    sring_head = (sring_head + 1) % 16;
    if (sring_n < 16) sring_n++;
}

/* Estimate fling velocity (logical px / ms) from recent samples in [now - 110 ms, now].
 * Trims up to 2 trailing soft lift-off samples (< 35% of recent peak or < 1.0 px) when
 * fingers relax so subtle releases preserve a smooth natural glide instead of collapsing to 0. */
static void estimate_fling_vel(gint64 now, double *out_vx, double *out_vy) {
    *out_vx = *out_vy = 0.0;
    if (sring_n < 1) return;
    int idxs[16];
    int m = 0;
    double peak_mag = 0.0;
    gint64 latest_t = sring[(sring_head - 1 + 16) % 16].t;
    for (int i = 0; i < sring_n; i++) {
        int idx = (sring_head - 1 - i + 16) % 16;
        if (latest_t - sring[idx].t > 110000) break;
        double mag = hypot(sring[idx].dx, sring[idx].dy);
        if (mag > peak_mag) peak_mag = mag;
        idxs[m++] = idx; /* newest first */
    }
    if (m == 0) return;
    /* Trim up to 2 trailing lift-off deceleration samples when fingers relax. */
    int start = 0;
    while (start < 2 && m - start >= 3) {
        int idx = idxs[start];
        double mag = hypot(sring[idx].dx, sring[idx].dy);
        if (latest_t - sring[idx].t <= 45000 && (mag < 1.0 || (peak_mag > 0.0 && mag < peak_mag * 0.35)))
            start++;
        else
            break;
    }
    int cnt = m - start;
    double vx = 0.0, vy = 0.0;
    if (cnt >= 2) {
        /* Use inter-sample intervals (excluding oldest sample's pre-window displacement)
         * with gentle recency weighting relative to latest_t. */
        double wsum_x = 0.0, wsum_y = 0.0, wtot = 0.0;
        for (int k = start; k < m - 1; k++) {
            int newer = idxs[k];
            int older = idxs[k + 1];
            double dt_ms = (sring[newer].t - sring[older].t) / 1000.0;
            if (dt_ms < 2.0) dt_ms = 2.0;
            double age_ms = (latest_t - sring[newer].t) / 1000.0;
            double w = exp(-age_ms / 55.0);
            wsum_x += (sring[newer].dx / dt_ms) * w;
            wsum_y += (sring[newer].dy / dt_ms) * w;
            wtot += w;
        }
        if (wtot > 0.0) {
            vx = wsum_x / wtot;
            vy = wsum_y / wtot;
        }
    } else if (cnt == 1) {
        /* Single coalesced gentle gesture within 55 ms: give a subtle bounded initial glide. */
        int idx = idxs[start];
        if (now - sring[idx].t <= 55000 && hypot(sring[idx].dx, sring[idx].dy) >= 1.5) {
            vx = fmax(-0.6, fmin(0.6, sring[idx].dx / 16.0));
            vy = fmax(-0.6, fmin(0.6, sring[idx].dy / 16.0));
        }
    }
    /* Smoothly attenuate over a relaxed finger-lift gap (35..115 ms) instead of a hard 60 ms cliff. */
    if (scroll_last_us && now > scroll_last_us) {
        double gap_ms = (now - scroll_last_us) / 1000.0;
        if (gap_ms > 115.0) { vx = vy = 0.0; }
        else if (gap_ms > 35.0) {
            double atten = exp(-(gap_ms - 35.0) / 80.0);
            vx *= atten;
            vy *= atten;
        }
    }
    double speed = hypot(vx, vy);
    if (speed > 0.55) {
        double gain = 1.0 + 0.42 * fmin((speed - 0.55) / 1.8, 2.4);
        vx *= gain;
        vy *= gain;
    }
    if (vx > 24.0) vx = 24.0; else if (vx < -24.0) vx = -24.0;
    if (vy > 24.0) vy = 24.0; else if (vy < -24.0) vy = -24.0;
    *out_vx = vx; *out_vy = vy;
}

static void stack_momentum(gint64 now, double *vx, double *vy) {
    if (prev_kinetic_us && now - prev_kinetic_us <= 220000) {
        if (prev_kinetic_vy * (*vy) > 0.0 && fabs(prev_kinetic_vy) > 0.35 && fabs(*vy) >= 0.55)
            *vy = fmax(-24.0, fmin(24.0, *vy + 0.75 * prev_kinetic_vy));
        if (prev_kinetic_vx * (*vx) > 0.0 && fabs(prev_kinetic_vx) > 0.35 && fabs(*vx) >= 0.55)
            *vx = fmax(-24.0, fmin(24.0, *vx + 0.75 * prev_kinetic_vx));
    }
    prev_kinetic_vx = prev_kinetic_vy = 0.0;
    prev_kinetic_us = 0;
}

static void stop_kinetic(void) {
    if (kinetic_timer_id) { g_source_remove(kinetic_timer_id); kinetic_timer_id = 0; }
    if (scroll_coasting) { scroll_dx = scroll_dy = 0.0; }
    kinetic_vx = kinetic_vy = 0.0;
    prev_kinetic_vx = prev_kinetic_vy = 0.0;
    prev_kinetic_us = 0;
    scroll_coasting = 0;
    clear_sring();
}

static void flush_scroll(void);

static gboolean on_kinetic_tick(gpointer data) {
    (void)data;
    gint64 now = g_get_monotonic_time();
    if (!scroll_coasting) {
        if (scroll_explicit_stop || now - scroll_last_us < 32000) { kinetic_last_us = now; return G_SOURCE_CONTINUE; }
        estimate_fling_vel(now, &kinetic_vx, &kinetic_vy);
        stack_momentum(now, &kinetic_vx, &kinetic_vy);
        if (hypot(kinetic_vx, kinetic_vy) < 0.025) { stop_kinetic(); return G_SOURCE_REMOVE; }
        scroll_coasting = 1;
        kinetic_last_us = now - 8000;
        if (scroll_trace_enabled())
            fprintf(stderr, "[orb-scroll] coast-start(fallback) vx=%.3f vy=%.3f ring=%d\n", kinetic_vx, kinetic_vy, sring_n);
    }
    double dt_ms = (now - kinetic_last_us) / 1000.0;
    kinetic_last_us = now;
    if (dt_ms <= 0.0 || dt_ms > 80.0) dt_ms = 8.0;
    double decay = exp(-dt_ms / 380.0);
    double step_x = kinetic_vx * dt_ms, step_y = kinetic_vy * dt_ms;
    kinetic_vx *= decay; kinetic_vy *= decay;
    if (hypot(kinetic_vx, kinetic_vy) < 0.012) {
        if (scroll_trace_enabled())
            fprintf(stderr, "[orb-scroll] coast-end vx=%.4f vy=%.4f\n", kinetic_vx, kinetic_vy);
        stop_kinetic();
        return G_SOURCE_REMOVE;
    }
    scroll_dx += step_x; scroll_dy += step_y;
    flush_scroll();
    return G_SOURCE_CONTINUE;
}

static void on_scroll_done(GObject *src, GAsyncResult *res, gpointer data) {
    (void)data;
    JSCValue *v = webkit_web_view_call_async_javascript_function_finish(WEBKIT_WEB_VIEW(src), res, NULL);
    g_clear_object(&v);
    scroll_inflight = 0;
    refresh_pointer_after_scroll();
    if (scroll_dx != 0.0 || scroll_dy != 0.0) flush_scroll();
}

static void flush_scroll(void) {
    if (scroll_inflight || !orb_host.web || (scroll_dx == 0.0 && scroll_dy == 0.0)) return;
    double dx = scroll_dx, dy = scroll_dy;
    guint32 m = (scroll_mods & 0xfu) | (scroll_coasting ? 16u : 0u);
    scroll_dx = scroll_dy = 0.0;
    scroll_inflight = 1;
    double ws = orb_host.wpe_scale > 0.0 ? orb_host.wpe_scale : 1.0;
    double sc = orb_host.scale > 0.0 ? orb_host.scale : 1.0;
    double uz = orb_host.user_zoom > 0.0 ? orb_host.user_zoom : 1.0;
    double page_zoom = (sc / ws) * uz;
    GVariantDict args;
    g_variant_dict_init(&args, NULL);
    g_variant_dict_insert(&args, "x", "d", pointer_x / page_zoom);
    g_variant_dict_insert(&args, "y", "d", pointer_y / page_zoom);
    g_variant_dict_insert(&args, "dx", "d", dx / uz);
    g_variant_dict_insert(&args, "dy", "d", dy / uz);
    g_variant_dict_insert(&args, "m", "u", m);
    static const char js[] =
        "const fn=window.__orbWpeScroll||(window.__orbWpeScroll=(x,y,dx,dy,m)=>{"
        "const c=window.__orbWpeScrollCache||(window.__orbWpeScrollCache="
        "{x:-1,y:-1,t:0,el:null,sc:null,ct:false,ax:0,tx:null,ty:null,rx:0,ry:0});"
        "const now=performance.now();const lk=!!(m&16);"
        "const el=lk&&c.el?.isConnected?c.el:(document.elementFromPoint(x,y)||document.documentElement);"
        "const same=c.el===el&&(lk||(Math.abs(c.x-x)<2&&Math.abs(c.y-y)<2&&now-c.t<180));"
        "const ev=new WheelEvent('wheel',{bubbles:true,cancelable:true,clientX:x,clientY:y,deltaX:dx,deltaY:dy,"
        "deltaMode:0,ctrlKey:!!(m&1),shiftKey:!!(m&2),altKey:!!(m&4),metaKey:!!(m&8)});"
        /* Key subpixel remainders `c.rx`/`c.ry` to the resolved scroll target `n` (never resetting on
         * direction changes, leaf turnover, >=2px finger jitter, or >=180ms pauses) so slow `scroll_factor=0.5`
         * touchpad frames accumulate losslessly to the exact top (0) and bottom boundaries (Bug L1). */
        "const apply=(n,sx,sy)=>{"
        "if(sx){if(c.tx!==n){c.tx=n;c.rx=0;}c.rx+=sx;"
        "const ix=c.rx>=0?Math.floor(c.rx):Math.ceil(c.rx);c.rx-=ix;"
        "if(ix)n.scrollLeft+=ix;"
        "else if(sx>0&&n.scrollLeft+n.clientWidth>=n.scrollWidth-0.6&&n.scrollLeft+n.clientWidth<n.scrollWidth)"
        "n.scrollLeft=n.scrollWidth-n.clientWidth;"
        "else if(sx<0&&n.scrollLeft>0&&n.scrollLeft<0.6)n.scrollLeft=0;}"
        "if(sy){if(c.ty!==n){c.ty=n;c.ry=0;}c.ry+=sy;"
        "const iy=c.ry>=0?Math.floor(c.ry):Math.ceil(c.ry);c.ry-=iy;"
        "if(iy)n.scrollTop+=iy;"
        "else if(sy>0&&n.scrollTop+n.clientHeight>=n.scrollHeight-0.6&&n.scrollTop+n.clientHeight<n.scrollHeight)"
        "n.scrollTop=n.scrollHeight-n.clientHeight;"
        "else if(sy<0&&n.scrollTop>0&&n.scrollTop<0.6)n.scrollTop=0;}};"
        /* Attach `cancel` on `window` (bubble phase, after `.cm-scroller` and ancestor wheel handlers),
         * never `AT_TARGET` on `el`, and resolve horizontal/vertical overflow ancestors independently so
         * an inner `overflow-x:auto` block never swallows vertical `dy` scrolling (Bug L1). */
        "const editor=el.closest('textarea,input,[contenteditable]:not([contenteditable=\"false\"])');"
        "if(editor){let handled=true;const cancel=e=>{handled=e.defaultPrevented;e.preventDefault()};"
        "window.addEventListener('wheel',cancel,{once:true,passive:false});"
        "try{el.dispatchEvent(ev)}finally{window.removeEventListener('wheel',cancel)}"
        "c.el=el;c.sc=null;c.x=x;c.y=y;c.t=now;"
        "if(handled){return;}"
        "if(editor.matches('textarea,input')){apply(editor,dx,dy);return;}"
        /* Each axis stops at its first declared viewport, even with no range
         * left. A diagonal wheel can therefore move two different wrappers. */
        "const scrollable=v=>v==='auto'||v==='scroll'||v==='overlay';"
        "for(let n=editor;n&&n!==document.body&&n!==document.documentElement;n=n.parentElement){"
        "const s=getComputedStyle(n),sx=dx&&scrollable(s.overflowX),sy=dy&&scrollable(s.overflowY);"
        "if(sx||sy)apply(n,sx?dx:0,sy?dy:0);"
        "if(sx)dx=0;if(sy)dy=0;if(!dx&&!dy)return;}"
        "return;}"
        "if(!el.dispatchEvent(ev)){c.el=el;c.sc=null;return;}"
        "const can=(n,dx,dy)=>{if(!n)return 0;"
        "const y=dy&&(dy<0?n.scrollTop>0:n.scrollTop+n.clientHeight<n.scrollHeight-0.05)?1:0;"
        "const x=dx&&(dx<0?n.scrollLeft>0:n.scrollLeft+n.clientWidth<n.scrollWidth-0.05)?2:0;return y|x;};"
        "const wheelTo=(n)=>{if(n&&!n.contains(el))n.dispatchEvent(new WheelEvent('wheel',{bubbles:false,cancelable:false,"
        "clientX:x,clientY:y,deltaX:dx,deltaY:dy,deltaMode:0,ctrlKey:!!(m&1),shiftKey:!!(m&2),altKey:!!(m&4),metaKey:!!(m&8)}));};"
        "const want=(Math.abs(dx)>Math.abs(dy)*1.2)?2:(Math.abs(dy)>Math.abs(dx)*1.2)?1:3;"
        "if(same&&c.sc&&c.sc.isConnected){const f=can(c.sc,dx,dy);"
        "if(f&&(f&want)){c.t=now;wheelTo(c.sc);apply(c.sc,(f&2)?dx:0,(f&1)?dy:0);return;}"
        "if(lk||(c.ct&&(c.ax&want))){c.t=now;return;}}"
        "let cur=el,sc=null,ct=false,ax=0;"
        "while(cur&&cur!==document.documentElement&&cur!==document.body){"
        "const cs=getComputedStyle(cur);"
        "const oy=cs.overflowY,ox=cs.overflowX;"
        "const sy=(oy==='auto'||oy==='scroll'||oy==='overlay')&&cur.scrollHeight>cur.clientHeight+0.05;"
        "const sx=(ox==='auto'||ox==='scroll'||ox==='overlay')&&cur.scrollWidth>cur.clientWidth+0.05;"
        "const f=can(cur,sx?dx:0,sy?dy:0);"
        "const b=(sy&&dy&&(cs.overscrollBehaviorY==='contain'||cs.overscrollBehaviorY==='none'))||"
        "(sx&&dx&&(cs.overscrollBehaviorX==='contain'||cs.overscrollBehaviorX==='none'));"
        "if(f){sc=cur;ct=b;ax=(sx?2:0)|(sy?1:0);wheelTo(cur);apply(cur,(f&2)?dx:0,(f&1)?dy:0);break;}"
        "if(b){sc=cur;ct=true;ax=(sx?2:0)|(sy?1:0);break;}"
        "cur=(cur.classList&&(cur.classList.contains('dock')||cur.classList.contains('btw-composer-dock'))&&cur.previousElementSibling)?cur.previousElementSibling:cur.parentElement;}"
        "if(!sc){sc=document.scrollingElement||document.documentElement;ax=3;apply(sc,dx,dy);}"
        "c.x=x;c.y=y;c.t=now;c.el=el;c.sc=sc;c.ct=ct;c.ax=ax;});"
        "fn(x,y,dx,dy,m);";
    webkit_web_view_call_async_javascript_function(orb_host.web, js, -1, g_variant_dict_end(&args),
                                                   NULL, NULL, NULL, on_scroll_done, NULL);
}

static double current_page_zoom(void) {
    double ws = orb_host.wpe_scale > 0.0 ? orb_host.wpe_scale : 1.0;
    double sc = orb_host.scale > 0.0 ? orb_host.scale : 1.0;
    double uz = orb_host.user_zoom > 0.0 ? orb_host.user_zoom : 1.0;
    return (sc / ws) * uz;
}

void orb_input_reset_resize(void) {
    /* A window resize or display-scale change invalidates prior click coordinates and releases any
     * held buttons in WebKit so mid-press resizes never leave BUTTON1 stuck (Quorum Q-C). */
    stop_kinetic();
    scroll_dx = scroll_dy = 0;
    release_held_buttons();
    last_click_ms = 0;
    last_click_btn = 0;
    last_click_count = 0;
    kinetic_brake_active = 0;
    refresh_pointer_after_scroll();
}

void orb_view_input(uint32_t kind, int32_t a, int32_t b, uint32_t c, uint32_t mods, const char *text, size_t len) {
    WPEView *v = orb_host.view;
    guint32 t = (guint32)(g_get_monotonic_time() / 1000);
    WPEModifiers m = (WPEModifiers)(mods & 0x1f);
    double ws = orb_host.wpe_scale > 0.0 ? orb_host.wpe_scale : 1.0;
    double x = a / ws, y = b / ws;
    WPEEvent *e = NULL;
    switch (kind) {
    case ORB_WV_IN_MOVE: {
        /* Even a one-pixel drag can select a narrow glyph (`PointerInputSpec` V2).
         * Only while a fast-coast kinetic brake is actively captured (`W5-3a` / `Q5-1` / `Q5-2`)
         * do we require > 2.3 dev px displacement before promoting the brake into `POINTER_DOWN`. */
        if (kinetic_brake_active) {
            double dist_dev = hypot(x - press_x, y - press_y) * ws;
            if (dist_dev <= 2.3) return;
            kinetic_brake_active = 0;
            if (!pointer_buttons) {
                pointer_buttons |= WPE_MODIFIER_POINTER_BUTTON1;
                last_click_x = press_x; last_click_y = press_y;
                last_click_btn = WPE_BUTTON_PRIMARY; last_click_ms = press_ms; last_click_count = 1;
                WPEEvent *dn = wpe_event_pointer_button_new(WPE_EVENT_POINTER_DOWN, v,
                    WPE_INPUT_SOURCE_MOUSE, press_ms, m | pointer_buttons, WPE_BUTTON_PRIMARY, press_x, press_y, 1);
                wpe_view_event(v, dn);
                wpe_event_unref(dn);
            }
        }
        if (pointer_buttons) {
            double page_zoom = current_page_zoom();
            if (fabs(x - last_click_x) > 4.0 * page_zoom || fabs(y - last_click_y) > 4.0 * page_zoom)
                last_click_count = 0;
        }
        double dx = x - pointer_x, dy = y - pointer_y;
        if (scroll_coasting && hypot(dx, dy) > 0.5) stop_kinetic();
        pointer_x = x, pointer_y = y; pointer_mods = m; pointer_known = 1;
        e = wpe_event_pointer_move_new(WPE_EVENT_POINTER_MOVE, v, WPE_INPUT_SOURCE_MOUSE, t, m | pointer_buttons, x, y, dx, dy);
        break;
    }
    case ORB_WV_IN_BUTTON: {
        guint btn = wpe_button(c & 0xffff), count = 0; /* WPE wants 0 on release */
        gboolean down = (c & 0x10000) != 0;
        WPEModifiers bbit = btn == WPE_BUTTON_PRIMARY ? WPE_MODIFIER_POINTER_BUTTON1
                          : btn == WPE_BUTTON_MIDDLE ? WPE_MODIFIER_POINTER_BUTTON2
                          : btn == WPE_BUTTON_SECONDARY ? WPE_MODIFIER_POINTER_BUTTON3 : 0;
        double page_zoom = current_page_zoom();
        int was_fast_coasting = scroll_coasting && hypot(kinetic_vx, kinetic_vy) >= 0.20;
        stop_kinetic();
        if (down && btn == WPE_BUTTON_PRIMARY && was_fast_coasting) {
            /* Tap-to-brake (`touchpad.tap_to_click = true` @ >= 200 logical px/s): halt coasting
             * immediately without setting BUTTON1 or clicking moving links; promotes on drag (Q5-1/W5-3). */
            last_click_ms = 0; last_click_btn = 0; last_click_count = 0;
            press_x = x; press_y = y; press_ms = t;
            kinetic_brake_active = 1;
            pointer_x = x; pointer_y = y; pointer_mods = m; pointer_known = 1;
            return;
        }
        if (!down && btn == WPE_BUTTON_PRIMARY && kinetic_brake_active) {
            pointer_buttons &= ~bbit;
            kinetic_brake_active = 0;
            pointer_x = x; pointer_y = y; pointer_mods = m; pointer_known = 1;
            refresh_pointer_after_scroll();
            return;
        }
        if (!down && !(pointer_buttons & bbit)) {
            kinetic_brake_active = 0;
            pointer_x = x; pointer_y = y; pointer_mods = m; pointer_known = 1;
            return;
        }
        if (down) {
            kinetic_brake_active = 0;
            pointer_buttons |= bbit;
            /* Track coherent spatial+temporal click count in host state: wpe_view_compute_press_count
             * ignores distance and would emit false count=3 paragraph selection on A -> far B -> B (Q-B). */
            if (btn == last_click_btn && last_click_count > 0 && (t - last_click_ms) <= 420 &&
                fabs(x - last_click_x) <= 8.5 * page_zoom && fabs(y - last_click_y) <= 5.0 * page_zoom) {
                count = last_click_count + 1;
            } else {
                count = 1;
            }
            last_click_x = x;
            last_click_y = y;
            last_click_btn = btn;
            last_click_ms = t;
            last_click_count = count;
        } else {
            pointer_buttons &= ~bbit;
        }
        /* DOM MouseEvent.buttons describes the state AFTER this transition. */
        WPEModifiers ev_mods = m | pointer_buttons;
        pointer_x = x, pointer_y = y; pointer_mods = m; pointer_known = 1;
        e = wpe_event_pointer_button_new(down ? WPE_EVENT_POINTER_DOWN : WPE_EVENT_POINTER_UP, v,
                                         WPE_INPUT_SOURCE_MOUSE, t, ev_mods, btn, x, y, count);
        break;
    }
    case ORB_WV_IN_SCROLL: {
        kinetic_brake_active = 0;
        gint64 now = g_get_monotonic_time();
        int is_subpx = (c & ORB_WV_SCROLL_SUBPX) != 0;
        int is_finger = is_subpx ? ((c & ORB_WV_SCROLL_FINGER) != 0) : 1;
        int is_stop = (c & ORB_WV_SCROLL_STOP) != 0;
        if (is_stop) {
            scroll_explicit_stop = 1;
            if (!is_finger) { stop_kinetic(); return; }
            if (scroll_coasting) return; /* ignore duplicate multi-axis axis_stop while already coasting */
            double vx = 0.0, vy = 0.0;
            estimate_fling_vel(now, &vx, &vy);
            stack_momentum(now, &vx, &vy);
            if (hypot(vx, vy) < 0.025) {
                if (scroll_trace_enabled())
                    fprintf(stderr, "[orb-scroll] stop-no-coast vx=%.4f vy=%.4f ring=%d gap=%.1fms\n",
                            vx, vy, sring_n, scroll_last_us ? (now - scroll_last_us) / 1000.0 : -1.0);
                stop_kinetic();
                return;
            }
            kinetic_vx = vx; kinetic_vy = vy;
            scroll_coasting = 1;
            kinetic_last_us = now - 8000;
            if (scroll_trace_enabled())
                fprintf(stderr, "[orb-scroll] coast-start(axis_stop) vx=%.3f vy=%.3f ring=%d\n", vx, vy, sring_n);
            if (!kinetic_timer_id) kinetic_timer_id = g_timeout_add(8, on_kinetic_tick, NULL);
            on_kinetic_tick(NULL); /* start coasting immediately at 0 ms latency */
            return;
        }
        if (!a && !b) { stop_kinetic(); return; }
        double dx = is_subpx ? (a / 64.0) : (a / orb_host.scale);
        double dy = is_subpx ? (b / 64.0) : (b / orb_host.scale);
        if (scroll_coasting) {
            /* Chained-flick momentum stacking: preserve same-direction coast velocity, brake on reversal. */
            if (is_finger && !(kinetic_vy * dy < 0.0 || kinetic_vx * dx < 0.0)) {
                prev_kinetic_vx = kinetic_vx;
                prev_kinetic_vy = kinetic_vy;
                prev_kinetic_us = now;
            } else {
                prev_kinetic_vx = prev_kinetic_vy = 0.0;
                prev_kinetic_us = 0;
            }
            if (kinetic_timer_id) { g_source_remove(kinetic_timer_id); kinetic_timer_id = 0; }
            scroll_coasting = 0;
            kinetic_vx = kinetic_vy = 0.0;
            clear_sring();
        } else if (is_finger && prev_kinetic_us) {
            if (prev_kinetic_vy * dy < 0.0 || prev_kinetic_vx * dx < 0.0) {
                prev_kinetic_vx = prev_kinetic_vy = 0.0;
                prev_kinetic_us = 0;
            }
        }
        if (!is_finger) {
            stop_kinetic();
        } else {
            if (scroll_last_us && now - scroll_last_us > 120000) clear_sring();
            push_sring(now, dx, dy);
            scroll_last_us = now;
            kinetic_last_us = now;
            scroll_explicit_stop = 0;
            if (!kinetic_timer_id && sring_n >= 1) {
                kinetic_timer_id = g_timeout_add(8, on_kinetic_tick, NULL);
            }
        }
        scroll_dx += dx;
        scroll_dy += dy;
        scroll_mods = (guint32)m;
        flush_scroll();
        return;
    }
    case ORB_WV_IN_KEY: {
        kinetic_brake_active = 0;
        stop_kinetic();
        guint keycode = (guint)a + 8, keyval = 0; /* evdev -> xkb keycode */
        WPEKeymap *km = wpe_display_get_keymap(wpe_view_get_display(v));
        if (c & ORB_WV_KEY_KEYSYM) {
            /* A keysym: its first physical key gives the keycode (KeyboardEvent.code).
             * For non-US layout keysyms absent from the headless US keymap, synthesize a non-zero
             * fallback keycode so WPE/WebKit never drops the key event. */
            WPEKeymapEntry *entries = NULL;
            guint n = 0, hw = (c >> 16) & 0xffffu;
            keyval = (guint)a, keycode = hw;
            if (!keycode && wpe_keymap_get_entries_for_keyval(km, keyval, &entries, &n) && n > 0)
                keycode = entries[0].keycode;
            if (!keycode) keycode = 38; /* fallback XKB keycode ('a') when absent from US keymap */
            g_free(entries);
        } else wpe_keymap_translate_keyboard_state(km, keycode, m, 0, &keyval, NULL, NULL, NULL);
        if ((m & (WPE_MODIFIER_KEYBOARD_CONTROL | WPE_MODIFIER_KEYBOARD_META)) && !(m & WPE_MODIFIER_KEYBOARD_ALT)) {
            gboolean shift = (m & WPE_MODIFIER_KEYBOARD_SHIFT) != 0;
            if (keyval == '=' || keyval == '+' || keyval == 0xffab) {
                if (b && orb_host.web) {
                    double z = orb_host.user_zoom > 0.0 ? orb_host.user_zoom : 1.0;
                    orb_host.user_zoom = fmin(5.0, round((z + 0.1) * 100.0) / 100.0);
                    orb_view_apply_zoom();
                }
                return;
            }
            if (keyval == '-' || keyval == '_' || keyval == 0xffad) {
                if (b && orb_host.web) {
                    double z = orb_host.user_zoom > 0.0 ? orb_host.user_zoom : 1.0;
                    orb_host.user_zoom = fmax(0.25, round((z - 0.1) * 100.0) / 100.0);
                    orb_view_apply_zoom();
                }
                return;
            }
            if (!shift && (keyval == '0' || keyval == 0xffb0)) {
                if (b && orb_host.web) {
                    orb_host.user_zoom = 1.0;
                    orb_view_apply_zoom();
                }
                return;
            }
        }
        if (b && (m & WPE_MODIFIER_KEYBOARD_CONTROL) && !(m & (WPE_MODIFIER_KEYBOARD_ALT | WPE_MODIFIER_KEYBOARD_META))) {
            gboolean shift = (m & WPE_MODIFIER_KEYBOARD_SHIFT) != 0;
            if (!shift && (keyval == 'c' || keyval == 'C')) {
                webkit_web_view_execute_editing_command(orb_host.web, WEBKIT_EDITING_COMMAND_COPY);
                return;
            }
            if (!shift && (keyval == 'x' || keyval == 'X')) {
                webkit_web_view_execute_editing_command(orb_host.web, WEBKIT_EDITING_COMMAND_CUT);
                return;
            }
            if (keyval == 'v' || keyval == 'V') {
                orb_clipboard_sync();
                webkit_web_view_execute_editing_command(orb_host.web,
                    shift ? WEBKIT_EDITING_COMMAND_PASTE_AS_PLAIN_TEXT : WEBKIT_EDITING_COMMAND_PASTE);
                return;
            }
            if (!shift && (keyval == 'a' || keyval == 'A')) {
                webkit_web_view_execute_editing_command(orb_host.web, WEBKIT_EDITING_COMMAND_SELECT_ALL);
                return;
            }
            if (keyval == 'z' || keyval == 'Z') {
                webkit_web_view_execute_editing_command(orb_host.web,
                    shift ? WEBKIT_EDITING_COMMAND_REDO : WEBKIT_EDITING_COMMAND_UNDO);
                return;
            }
        }
        e = wpe_event_keyboard_new(b ? WPE_EVENT_KEYBOARD_KEY_DOWN : WPE_EVENT_KEYBOARD_KEY_UP, v,
                                   WPE_INPUT_SOURCE_KEYBOARD, t, m, keycode, keyval);
        break;
    }
    case ORB_WV_IN_IME_COMMIT:
    case ORB_WV_IN_IME_PREEDIT:
        orb_ime_input(kind, (uint32_t)a, (uint32_t)b, text, len);
        return;
    case ORB_WV_IN_FOCUS: {
        orb_host.focused = a != 0;
        WPEToplevel *top = wpe_view_get_toplevel(v);
        if (top) wpe_toplevel_state_changed(top, a ? WPE_TOPLEVEL_STATE_ACTIVE : WPE_TOPLEVEL_STATE_NONE);
        if (a) { orb_clipboard_sync(); wpe_view_focus_in(v); }
        else { stop_kinetic(); release_held_buttons(); pointer_known = 0; last_click_count = 0; kinetic_brake_active = 0; wpe_view_focus_out(v); }
        if (orb_host.web)
            webkit_web_view_evaluate_javascript(orb_host.web,
                a ? "document.documentElement&&(document.documentElement.dataset.windowFocused='true');window.dispatchEvent(new CustomEvent('orb:window-focus',{detail:true}))"
                  : "document.documentElement&&(document.documentElement.dataset.windowFocused='false');window.dispatchEvent(new CustomEvent('orb:window-focus',{detail:false}))",
                -1, NULL, NULL, NULL, NULL, NULL);
        return;
    }
    default:
        return;
    }
    wpe_view_event(v, e);
    wpe_event_unref(e);
}
