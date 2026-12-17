/* The web view: a WPEPlatform headless display whose views hand every rendered buffer to LeanUI
 * as a memfd frame instead of dropping it. WebKit renders the next frame only once LeanUI sends
 * ORB_WV_FRAME_SHOWN (a DMA-BUF it took) or ORB_WV_FRAME_DONE (a copied frame) for the previous one,
 * which keeps the two processes in step. */
#define _GNU_SOURCE
#include "host.h"
#include <fcntl.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include <wpe/headless/wpe-headless.h>

static void send_u32(uint32_t type, uint32_t v) { orb_host_send(type, &v, 4, NULL, 0, NULL, 0); }

/* Sends WebKit's DMA-BUF itself: LeanUI imports it into Vulkan (no copy) and the buffer stays
 * ours, untouched by WebKit, until FRAME_DONE. */
static gboolean export_dmabuf(WPEBufferDMABuf *b, int w, int h, GError **error) {
    OrbWvDmabuf f = {++orb_host.next_id, (uint32_t)w, (uint32_t)h, wpe_buffer_dma_buf_get_format(b), 0, 0, 0, {0}, {0}};
    guint64 mod = wpe_buffer_dma_buf_get_modifier(b);
    f.modifier_lo = (uint32_t)mod;
    f.modifier_hi = (uint32_t)(mod >> 32);
    f.n_planes = MIN(wpe_buffer_dma_buf_get_n_planes(b), ORB_WV_MAX_PLANES);
    int fds[ORB_WV_MAX_PLANES];
    for (guint i = 0; i < f.n_planes; i++) {
        fds[i] = wpe_buffer_dma_buf_get_fd(b, i);
        f.offsets[i] = wpe_buffer_dma_buf_get_offset(b, i);
        f.strides[i] = wpe_buffer_dma_buf_get_stride(b, i);
    }
    if (f.n_planes == 0 || orb_host_send(ORB_WV_FRAME_DMABUF, &f, sizeof f, NULL, 0, fds, (int)f.n_planes)) {
        g_set_error_literal(error, WPE_VIEW_ERROR, WPE_VIEW_ERROR_RENDER_FAILED, "send dmabuf");
        return FALSE;
    }
    orb_host.shown_id = f.id;
    return TRUE;
}

/* Copies the buffer's premultiplied BGRA pixels into a sealed memfd and sends it, unless LeanUI
 * takes DMA-BUFs and this is one. */
static gboolean export_frame(WPEBuffer *buffer, GError **error) {
    int w = wpe_buffer_get_width(buffer), h = wpe_buffer_get_height(buffer);
    if (orb_host.dmabuf_ok && WPE_IS_BUFFER_DMA_BUF(buffer)) return export_dmabuf(WPE_BUFFER_DMA_BUF(buffer), w, h, error);
    GBytes *px;
    uint32_t stride;
    if (WPE_IS_BUFFER_SHM(buffer)) {
        px = wpe_buffer_shm_get_data(WPE_BUFFER_SHM(buffer));
        stride = wpe_buffer_shm_get_stride(WPE_BUFFER_SHM(buffer));
    } else {
        if (!(px = wpe_buffer_import_to_pixels(buffer, error))) return FALSE;
        stride = (uint32_t)w * 4; /* rows come back unpadded */
    }
    gsize size = 0;
    const void *data = g_bytes_get_data(px, &size);
    if (w <= 0 || h <= 0 || size < (gsize)stride * (gsize)h) {
        g_set_error_literal(error, WPE_VIEW_ERROR, WPE_VIEW_ERROR_RENDER_FAILED, "short frame");
        return FALSE;
    }
    size = (gsize)stride * (gsize)h;
    int fd = memfd_create("orb-webview-frame", MFD_CLOEXEC | MFD_ALLOW_SEALING);
    void *map = MAP_FAILED;
    if (fd >= 0 && ftruncate(fd, (off_t)size) == 0) map = mmap(NULL, size, PROT_WRITE, MAP_SHARED, fd, 0);
    if (map == MAP_FAILED) {
        if (fd >= 0) close(fd);
        g_set_error_literal(error, WPE_VIEW_ERROR, WPE_VIEW_ERROR_RENDER_FAILED, "memfd");
        return FALSE;
    }
    memcpy(map, data, size);
    if (WPE_IS_BUFFER_DMA_BUF(buffer)) {
        guint32 fmt = wpe_buffer_dma_buf_get_format(WPE_BUFFER_DMA_BUF(buffer));
        if (fmt == 0x34325258 || fmt == 0x34324258) { /* XR24/XB24: X byte is padding */
            uint8_t *p = map;
            for (gsize i = 3; i < size; i += 4) p[i] = 0xff;
        }
    }
    munmap(map, size);
    fcntl(fd, F_ADD_SEALS, F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE | F_SEAL_SEAL);
    OrbWvFrame f = {++orb_host.next_id, (uint32_t)w, (uint32_t)h, stride, ORB_WV_FOURCC_ARGB8888};
    int rc = orb_host_send(ORB_WV_FRAME, &f, sizeof f, NULL, 0, &fd, 1);
    close(fd);
    if (rc) {
        g_set_error_literal(error, WPE_VIEW_ERROR, WPE_VIEW_ERROR_RENDER_FAILED, "send");
        return FALSE;
    }
    orb_host.shown_id = f.id;
    return TRUE;
}

/* Replaces WPEViewHeadless::render_buffer (the class vtable is public ABI). */
static gboolean render_buffer(WPEView *view, WPEBuffer *buffer, const WPERectangle *damage, guint n_damage,
                              GError **error) {
    (void)view; (void)damage; (void)n_damage;
    int slot = -1; /* found before sending, so LeanUI never holds a frame the host did not record */
    for (int i = 0; i < ORB_WV_MAX_HELD && slot < 0; i++) if (!orb_host.held[i].buffer) slot = i;
    if (slot < 0) { /* cannot happen: WebKit renders only after flush_rendered found a free slot */
        g_set_error_literal(error, WPE_VIEW_ERROR, WPE_VIEW_ERROR_RENDER_FAILED, "all frame slots held");
        return FALSE;
    }
    if (!export_frame(buffer, error)) return FALSE;
    orb_host.held[slot].buffer = g_object_ref(buffer);
    orb_host.held[slot].id = orb_host.shown_id;
    orb_host.held[slot].shown = orb_host.held[slot].rendered = 0;
    return TRUE;
}

static int held_slot(uint32_t id) {
    for (int i = 0; i < ORB_WV_MAX_HELD; i++) if (orb_host.held[i].buffer && orb_host.held[i].id == id) return i;
    return -1;
}

/* Lets WebKit render the next frame (into another buffer) for each frame LeanUI took, while a slot
 * is free for it. */
static void flush_rendered(void) {
    int used = 0;
    for (int i = 0; i < ORB_WV_MAX_HELD; i++) used += orb_host.held[i].buffer != NULL;
    for (int i = 0; i < ORB_WV_MAX_HELD && used < ORB_WV_MAX_HELD; i++) {
        if (!orb_host.held[i].buffer || !orb_host.held[i].shown || orb_host.held[i].rendered) continue;
        orb_host.held[i].rendered = 1;
        wpe_view_buffer_rendered(orb_host.view, orb_host.held[i].buffer);
    }
}

/* LeanUI took the frame. */
void orb_view_frame_shown(uint32_t id) {
    int i = held_slot(id);
    if (i < 0) return;
    orb_host.held[i].shown = 1;
    flush_rendered();
}

/* LeanUI no longer reads the frame (its copy is made, or its GPU stopped sampling the DMA-BUF). */
void orb_view_frame_done(uint32_t id) {
    int i = held_slot(id);
    if (i < 0) return;
    WPEBuffer *b = orb_host.held[i].buffer;
    if (!orb_host.held[i].rendered) wpe_view_buffer_rendered(orb_host.view, b); /* WebKit's order */
    orb_host.held[i].buffer = NULL;
    wpe_view_buffer_released(orb_host.view, b);
    g_object_unref(b);
    flush_rendered(); /* a slot is free again */
}

static void on_message(WebKitUserContentManager *m, JSCValue *value, gpointer data) {
    (void)m; (void)data;
    char *s = jsc_value_is_string(value) ? jsc_value_to_string(value) : jsc_value_to_json(value, 0);
    if (s) orb_host_send(ORB_WV_MESSAGE, s, strlen(s), NULL, 0, NULL, 0);
    g_free(s);
}

static void on_eval(GObject *src, GAsyncResult *res, gpointer data) {
    uint32_t head[2] = {GPOINTER_TO_UINT(data), 1};
    GError *err = NULL;
    JSCValue *v = webkit_web_view_evaluate_javascript_finish(WEBKIT_WEB_VIEW(src), res, &err);
    char *s = NULL;
    if (!v) head[1] = 0, s = g_strdup(err ? err->message : "error");
    else if (jsc_value_is_undefined(v) || jsc_value_is_null(v)) s = g_strdup("");
    else s = jsc_value_is_string(v) ? jsc_value_to_string(v) : jsc_value_to_json(v, 0);
    orb_host_send(ORB_WV_EVAL_RESULT, head, sizeof head, s ? s : "", s ? strlen(s) : 0, NULL, 0);
    g_free(s);
    g_clear_error(&err);
    g_clear_object(&v);
}

void orb_view_eval(uint32_t id, const char *script) {
    webkit_web_view_evaluate_javascript(orb_host.web, script, -1, NULL, NULL, NULL,
                                        id ? on_eval : NULL, id ? GUINT_TO_POINTER(id) : NULL);
}

static GQueue pending_posts = G_QUEUE_INIT;
static int load_pending;

static void dispatch_post_now(const char *message) {
    GVariantDict args;
    g_variant_dict_init(&args, NULL);
    g_variant_dict_insert(&args, "m", "s", message);
    webkit_web_view_call_async_javascript_function(orb_host.web, "window.__orbReceive && window.__orbReceive(m)", -1,
                                                   g_variant_dict_end(&args), NULL, NULL, NULL, NULL, NULL);
}

void orb_view_begin_load(void) {
    char *old;
    while ((old = g_queue_pop_head(&pending_posts)) != NULL) g_free(old);
    load_pending = 1;
}

void orb_view_post(const char *message) {
    if (!message) return;
    if (load_pending) {
        if (g_queue_get_length(&pending_posts) >= 64) g_free(g_queue_pop_head(&pending_posts));
        g_queue_push_tail(&pending_posts, g_strdup(message));
        return;
    }
    dispatch_post_now(message);
}

static void sync_window_focus_js(WebKitWebView *web) {
    if (!web) return;
    webkit_web_view_evaluate_javascript(web,
        orb_host.focused
            ? "document.documentElement&&(document.documentElement.dataset.windowFocused='true')"
            : "document.documentElement&&(document.documentElement.dataset.windowFocused='false');window.dispatchEvent(new CustomEvent('orb:window-focus',{detail:false}))",
        -1, NULL, NULL, NULL, NULL, NULL);
}

static void on_load(WebKitWebView *web, WebKitLoadEvent ev, gpointer data) {
    (void)data;
    if (ev == WEBKIT_LOAD_STARTED || ev == WEBKIT_LOAD_COMMITTED) orb_view_apply_zoom();
    if (ev == WEBKIT_LOAD_COMMITTED) {
        const char *uri = webkit_web_view_get_uri(web);
        if (uri && *uri && strcmp(uri, "about:blank") != 0)
            g_clear_pointer(&orb_host.inline_html, g_free);
        sync_window_focus_js(web);
    }
    send_u32(ORB_WV_LOAD_STATE, (uint32_t)ev);
    if (ev == WEBKIT_LOAD_FINISHED) {
        load_pending = 0;
        orb_view_apply_zoom();
        sync_window_focus_js(web);
        char *queued;
        while ((queued = g_queue_pop_head(&pending_posts)) != NULL) {
            dispatch_post_now(queued);
            g_free(queued);
        }
        static const char loaded[] = "{\"command\":\"__leanui_loaded\"}";
        orb_host_send(ORB_WV_MESSAGE, loaded, sizeof loaded - 1, NULL, 0, NULL, 0);
    }
}

static gboolean on_load_failed(WebKitWebView *web, WebKitLoadEvent ev, char *uri, GError *err, gpointer data) {
    (void)web; (void)ev; (void)uri; (void)err; (void)data;
    load_pending = 0;
    char *old;
    while ((old = g_queue_pop_head(&pending_posts)) != NULL) g_free(old);
    return FALSE;
}

static void on_crash(WebKitWebView *web, WebKitWebProcessTerminationReason reason, gpointer data) {
    (void)data;
    orb_input_reset_resize();
    orb_ime_reset_crash();
    send_u32(ORB_WV_CRASHED, (uint32_t)reason);
    for (int i = 0; i < ORB_WV_MAX_HELD; i++) g_clear_object(&orb_host.held[i].buffer);
    load_pending = 1;
    if (orb_host.inline_html) webkit_web_view_load_html(web, orb_host.inline_html, NULL);
    else webkit_web_view_reload(web);
}

void orb_view_apply_zoom(void) {
    if (!orb_host.web) return;
    double ws = orb_host.wpe_scale > 0.0 ? orb_host.wpe_scale : 1.0;
    double sc = orb_host.scale > 0.0 ? orb_host.scale : 1.0;
    double uz = orb_host.user_zoom > 0.0 ? orb_host.user_zoom : 1.0;
    webkit_web_view_set_zoom_level(orb_host.web, (sc / ws) * uz);
}

void orb_view_resize(uint32_t width, uint32_t height, uint32_t scale120) {
    WPEToplevel *top = wpe_view_get_toplevel(orb_host.view);
    /* Release held buttons and reset input state BEFORE updating `wpe_scale` so any synthetic
     * POINTER_UP uses the coordinate space in which the button was originally pressed. */
    orb_input_reset_resize();
    uint32_t s = scale120 ? scale120 : 120;
    orb_host.scale = s / 120.0;
    /* Keep WPEToplevel on an integer device scale (1.0 when scale120 is fractional) and apply the
     * fractional DPI factor via WebKit pageZoomFactor: WebKit 2.54's pixelSnappedIntRect collapses
     * ~57% of bottom/right 1px CSS borders under fractional deviceScaleFactor and truncates buffer
     * sizes by 1px when width/height is not an integer multiple of scale. */
    orb_host.wpe_scale = (s % 120u == 0u) ? (s / 120.0) : 1.0;
    if (orb_host.user_zoom <= 0.0) orb_host.user_zoom = 1.0;
    if (!top) return;
    wpe_toplevel_scale_changed(top, orb_host.wpe_scale);
    orb_view_apply_zoom();
    int lw = (int)(width / orb_host.wpe_scale + 0.5);
    int lh = (int)(height / orb_host.wpe_scale + 0.5);
    wpe_toplevel_resize(top, lw > 0 ? lw : 1, lh > 0 ? lh : 1);
}

/* WebKit's cursor (a CSS name) reaches LeanUI as an orbNative-style message, which LeanUI maps to
 * a Wayland cursor shape. */
static void set_cursor_from_name(WPEView *view, const char *name) {
    (void)view;
    /* CSS cursor keywords are lowercase letters and dashes; anything else is the default. */
    if (!name || !*name || name[strspn(name, "abcdefghijklmnopqrstuvwxyz-")] != '\0') name = "default";
    char *json = g_strdup_printf("{\"command\":\"__leanui_cursor\",\"args\":\"%s\"}", name);
    orb_host_send(ORB_WV_MESSAGE, json, strlen(json), NULL, 0, NULL, 0);
    g_free(json);
}

/* Headless WPE cannot draw a GTK popup menu; forward WebKit's stock edit/link actions to LeanUI's GPU menu. */
static gboolean on_context_menu(WebKitWebView *web, WebKitContextMenu *menu, WebKitHitTestResult *hit, gpointer data) {
    (void)web; (void)data;
    /* LeanUI's native GPU popup grabs pointer input until dismissed and swallows the matching
     * secondary button-up; release BUTTON3 now so subsequent left-click drags stay untainted. */
    orb_input_release_secondary();
    gboolean can_copy = webkit_hit_test_result_context_is_selection(hit);
    gboolean can_edit = webkit_hit_test_result_context_is_editable(hit);
    gboolean can_cut = FALSE, can_paste = can_edit;
    for (GList *l = webkit_context_menu_get_items(menu); l; l = l->next) {
        WebKitContextMenuItem *it = (WebKitContextMenuItem *)l->data;
        GAction *ga = webkit_context_menu_item_get_gaction(it);
        gboolean en = !ga || g_action_get_enabled(ga);
        WebKitContextMenuAction act = webkit_context_menu_item_get_stock_action(it);
        if (act == WEBKIT_CONTEXT_MENU_ACTION_COPY && en) can_copy = TRUE;
        if (act == WEBKIT_CONTEXT_MENU_ACTION_CUT && en) can_cut = TRUE;
        if (act == WEBKIT_CONTEXT_MENU_ACTION_PASTE && en) can_paste = TRUE;
    }
    const char *raw_link = webkit_hit_test_result_context_is_link(hit) ? webkit_hit_test_result_get_link_uri(hit) : NULL;
    gchar *esc_link = raw_link ? g_strescape(raw_link, NULL) : g_strdup("");
    char *json = g_strdup_printf("{\"command\":\"__leanui_web_menu\",\"args\":{\"copy\":%s,\"cut\":%s,\"paste\":%s,\"link\":\"%s\"}}",
                                 can_copy ? "true" : "false", can_cut ? "true" : "false", can_paste ? "true" : "false", esc_link);
    orb_host_send(ORB_WV_MESSAGE, json, strlen(json), NULL, 0, NULL, 0);
    g_free(json);
    g_free(esc_link);
    return TRUE;
}

int orb_view_start(uint32_t width, uint32_t height, uint32_t scale120) {
    WPEViewClass *klass = g_type_class_ref(WPE_TYPE_VIEW_HEADLESS);
    klass->render_buffer = render_buffer;
    klass->set_cursor_from_name = set_cursor_from_name;
    WPEDisplay *display = wpe_display_headless_new();
    wpe_display_set_available_input_devices(display, WPE_AVAILABLE_INPUT_DEVICE_MOUSE | WPE_AVAILABLE_INPUT_DEVICE_KEYBOARD);
    WPESettings *wpe_s = wpe_display_get_settings(display);
    if (wpe_s) {
        wpe_settings_set_uint32(wpe_s, WPE_SETTING_DOUBLE_CLICK_TIME, 500, WPE_SETTINGS_SOURCE_PLATFORM, NULL);
        wpe_settings_set_uint32(wpe_s, WPE_SETTING_DOUBLE_CLICK_DISTANCE, 12, WPE_SETTINGS_SOURCE_PLATFORM, NULL);
    }
    orb_theme_init(display);
    orb_clipboard_init(display);
    WebKitUserContentManager *ucm = webkit_user_content_manager_new();
    /* Register both `orbNative` and generic `leanuiNative` channels for hybrid apps. */
    g_signal_connect(ucm, "script-message-received::orbNative", G_CALLBACK(on_message), NULL);
    webkit_user_content_manager_register_script_message_handler(ucm, "orbNative", NULL);
    g_signal_connect(ucm, "script-message-received::leanuiNative", G_CALLBACK(on_message), NULL);
    webkit_user_content_manager_register_script_message_handler(ucm, "leanuiNative", NULL);
    /* Under fractional pageZoomFactor (e.g. 1.6x at scale120 = 192), WebKit 2.54's native
     * Element.prototype.scrollBy / scrollTo scale composited paint by zoom*delta while RenderBox
     * scroll offsets move by 1*delta. Route instant scrolls through scrollLeft/scrollTop and keep
     * subpixel remainders so fractional deltas are not truncated away. */
    static const char zoom_scroll_guard_js[] =
        "(()=>{if(typeof Element==='undefined')return;const p=Element.prototype;"
        "if(p.scrollBy&&p.scrollBy.__orbSubpixelScrollSafe)return;"
        "const remainders=new WeakMap();"
        "const stepAxis=(el,axis,delta)=>{"
        "if(!delta||!Number.isFinite(delta))return;const sign=delta>0?1:-1;let rem=remainders.get(el);"
        "if(!rem){rem={rx:0,ry:0,lx:el.scrollLeft,ly:el.scrollTop,sx:0,sy:0};remainders.set(el,rem);}"
        "if(axis==='y'){const cur=el.scrollTop;"
        "if(Math.abs(cur-rem.ly)>0.01||(rem.sy!==0&&rem.sy!==sign))rem.ry=0;"
        "rem.sy=sign;const total=rem.ry+delta;el.scrollTop=cur+total;const next=el.scrollTop;"
        "const sh=el.scrollHeight,ch=el.clientHeight;"
        "const hitEdge=(typeof sh==='number'&&typeof ch==='number'&&sh<=ch)||(delta<0&&next<=0)||(delta>0&&typeof sh==='number'&&typeof ch==='number'&&next+ch>=sh-0.5);"
        "const rawRy=total-(next-cur);rem.ry=(hitEdge||Math.abs(rawRy)>=1)?0:rawRy;rem.ly=next;"
        "}else{const cur=el.scrollLeft;"
        "if(Math.abs(cur-rem.lx)>0.01||(rem.sx!==0&&rem.sx!==sign))rem.rx=0;"
        "rem.sx=sign;const total=rem.rx+delta;el.scrollLeft=cur+total;const next=el.scrollLeft;"
        "const sw=el.scrollWidth,cw=el.clientWidth;"
        "const hitEdge=(typeof sw==='number'&&typeof cw==='number'&&sw<=cw)||(delta<0&&next<=0)||(delta>0&&typeof sw==='number'&&typeof cw==='number'&&next+cw>=sw-0.5);"
        "const rawRx=total-(next-cur);rem.rx=(hitEdge||Math.abs(rawRx)>=1)?0:rawRx;rem.lx=next;}};"
        "const origBy=p.scrollBy;"
        "const patchedBy=function(a,b){"
        "if(typeof a==='number'){if(a)stepAxis(this,'x',a);if(b)stepAxis(this,'y',b);return;}"
        "if(a&&typeof a==='object'&&a.behavior!=='smooth'){if(a.left)stepAxis(this,'x',a.left);if(a.top)stepAxis(this,'y',a.top);return;}"
        "if(a!==undefined&&origBy)return origBy.apply(this,arguments);};"
        "patchedBy.__orbZoomSafe=true;patchedBy.__orbSubpixelScrollSafe=true;p.scrollBy=patchedBy;"
        "const origTo=p.scrollTo;"
        "const patchedTo=function(a,b){"
        "if(arguments.length>=2&&typeof a==='number'){this.scrollLeft=a;if(b!==undefined)this.scrollTop=b;remainders.delete(this);return;}"
        "if(a&&typeof a==='object'&&a.behavior!=='smooth'){"
        "if(a.left!==undefined)this.scrollLeft=a.left;if(a.top!==undefined)this.scrollTop=a.top;remainders.delete(this);return;}"
        "if(origTo)return origTo.apply(this,arguments);};"
        "patchedTo.__orbZoomSafe=true;patchedTo.__orbSubpixelScrollSafe=true;p.scrollTo=patchedTo;p.scroll=patchedTo;})();";
    WebKitUserScript *zoom_guard = webkit_user_script_new(
        zoom_scroll_guard_js, WEBKIT_USER_CONTENT_INJECT_ALL_FRAMES,
        WEBKIT_USER_SCRIPT_INJECT_AT_DOCUMENT_START, NULL, NULL);
    webkit_user_content_manager_add_script(ucm, zoom_guard);
    webkit_user_script_unref(zoom_guard);
    const char *extra_init_js = getenv("LEANUI_WEBVIEW_INIT_JS");
    if (extra_init_js && *extra_init_js) {
        WebKitUserScript *extra = webkit_user_script_new(
            extra_init_js, WEBKIT_USER_CONTENT_INJECT_TOP_FRAME,
            WEBKIT_USER_SCRIPT_INJECT_AT_DOCUMENT_START, NULL, NULL);
        webkit_user_content_manager_add_script(ucm, extra);
        webkit_user_script_unref(extra);
    }
    WebKitWebContext *ctx = NULL;
    if (orb_shell_context(&ctx) < 0) return g_object_unref(ucm), g_object_unref(display), 1;
    orb_host.web = WEBKIT_WEB_VIEW(ctx ? g_object_new(WEBKIT_TYPE_WEB_VIEW, "display", display, "user-content-manager", ucm, "web-context", ctx, NULL)
                                       : g_object_new(WEBKIT_TYPE_WEB_VIEW, "display", display, "user-content-manager", ucm, NULL));
    int shell_rc = ctx ? orb_shell_configure(orb_host.web, ucm) : 0;
    if (ctx) g_object_unref(ctx);
    g_object_unref(ucm);
    g_object_unref(display);
    if (shell_rc) return 1;
    orb_host.view = webkit_web_view_get_wpe_view(orb_host.web);
    orb_ime_attach(orb_host.web);
    if (!orb_host.view) return 1;
    g_signal_connect(orb_host.web, "load-changed", G_CALLBACK(on_load), NULL);
    g_signal_connect(orb_host.web, "load-failed", G_CALLBACK(on_load_failed), NULL);
    g_signal_connect(orb_host.web, "web-process-terminated", G_CALLBACK(on_crash), NULL);
    g_signal_connect(orb_host.web, "context-menu", G_CALLBACK(on_context_menu), NULL);
    orb_view_resize(width, height, scale120);
    orb_host.focused = 1;
    WPEToplevel *top = wpe_view_get_toplevel(orb_host.view);
    if (top) wpe_toplevel_state_changed(top, WPE_TOPLEVEL_STATE_ACTIVE);
    wpe_view_focus_in(orb_host.view);
    return 0;
}
