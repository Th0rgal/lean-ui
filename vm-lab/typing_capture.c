#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#include <wayland-client.h>
#include "capture.h"

typedef struct zwlr_screencopy_frame_v1 Frame;
static struct zwlr_screencopy_manager_v1 *manager;
static struct wl_shm *shm;
static struct wl_output *output;
static struct wl_buffer *buffer;
static unsigned char *pixels, *gray;
static uint32_t width, height, stride, format;
static int copied, flip;
static uint64_t stamp;

static void global(void *data, struct wl_registry *r, uint32_t id,
                   const char *name, uint32_t version) {
    (void)data;
    (void)version;
    if (!strcmp(name, wl_output_interface.name)) {
        if (output) exit(2);
        output = wl_registry_bind(r, id, &wl_output_interface, 1);
    }
    if (!strcmp(name, wl_shm_interface.name))
        shm = wl_registry_bind(r, id, &wl_shm_interface, 1);
    if (!strcmp(name, zwlr_screencopy_manager_v1_interface.name))
        manager = wl_registry_bind(r, id, &zwlr_screencopy_manager_v1_interface, 1);
}

static void removed(void *data, struct wl_registry *r, uint32_t id) {
    (void)data;
    (void)r;
    (void)id;
    exit(2); // Fixed isolated session only.
}

static void offer(void *data, Frame *f, uint32_t fmt, uint32_t w, uint32_t h, uint32_t pitch) {
    (void)data;
    if (copied || w != width || h != height || pitch < 4*w || pitch > 65536 ||
        (fmt != WL_SHM_FORMAT_XRGB8888 && fmt != WL_SHM_FORMAT_ARGB8888 &&
         fmt != WL_SHM_FORMAT_XBGR8888 && fmt != WL_SHM_FORMAT_ABGR8888)) exit(2);
    if (!buffer) {
        format = fmt;
        stride = pitch;
        int size = pitch*h;
        int fd = memfd_create("composer", MFD_CLOEXEC);
        if (fd < 0 || ftruncate(fd, size)) exit(2);
        pixels = mmap(NULL, size, PROT_READ, MAP_SHARED, fd, 0);
        gray = malloc(w*h);
        if (pixels == MAP_FAILED || !gray) exit(2);
        struct wl_shm_pool *pool = wl_shm_create_pool(shm, fd, size);
        close(fd);
        if (!pool) exit(2);
        buffer = wl_shm_pool_create_buffer(pool, 0, w, h, pitch, fmt);
        wl_shm_pool_destroy(pool);
        if (!buffer) exit(2);
    }
    if (pitch != stride || fmt != format) exit(2);
    copied = 1;
    zwlr_screencopy_frame_v1_copy(f, buffer);
}

static void flags(void *data, Frame *f, uint32_t bits) {
    (void)data;
    (void)f;
    if (!copied || flip != -1 || bits > 1) exit(2);
    flip = bits;
}

static void ready(void *data, Frame *f, uint32_t hi, uint32_t lo, uint32_t ns) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) || flip < 0 || stamp || ns >= 1000000000) exit(2);
    // The protocol timestamp has an unspecified epoch.
    stamp = t.tv_sec * 1000000000ULL + t.tv_nsec;
    (void)data;
    (void)f;
    (void)hi;
    (void)lo;
}

static void failed(void *data, Frame *f) {
    (void)data;
    (void)f;
    exit(2);
}

static void send_frame(void) {
    int bgr = format == WL_SHM_FORMAT_XBGR8888 || format == WL_SHM_FORMAT_ABGR8888;
    for (unsigned y = 0; y < height; y++) {
        unsigned char *row = pixels + stride * (flip ? height-1-y : y);
        for (unsigned x = 0; x < width; x++) {
            uint32_t p;
            memcpy(&p, row + x*4, 4);
            unsigned r = (p >> (bgr ? 0 : 16)) & 255, g = (p >> 8) & 255;
            unsigned b = (p >> (bgr ? 16 : 0)) & 255;
            // Pillow RGB to L fixed-point coefficients.
            gray[y*width+x] = (19595*r + 38470*g + 7471*b + 32768) >> 16;
        }
    }
    if (!fwrite(&stamp, sizeof stamp, 1, stdout) ||
        !fwrite(gray, width*height, 1, stdout) || fflush(stdout)) exit(2);
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    int a[5];
    for (int i = 0; i < 5; i++) {
        char *end;
        long n = strtol(argv[i+1], &end, 10);
        if (*end || n < 0 || n > 4096) return 2;
        a[i] = n;
    }
    if (!a[2] || !a[3] || (a[4] != 120 && a[4] != 192)) return 2;
    width = a[2]*a[4]/120;
    height = a[3]*a[4]/120;
    struct wl_display *d = wl_display_connect(NULL);
    if (!d) return 2;
    struct wl_registry *r = wl_display_get_registry(d);
    const struct wl_registry_listener reg = {global, removed};
    const struct zwlr_screencopy_frame_v1_listener listener = {
        .buffer = offer, .flags = flags, .ready = ready, .failed = failed
    };
    if (!r || wl_registry_add_listener(r, &reg, NULL) || wl_display_roundtrip(d) < 0 ||
        !manager || !output || !shm) return 2;
    if (putchar('R') == EOF || fflush(stdout)) return 2;
    while (getchar() == 'C') {
        stamp = copied = 0;
        flip = -1;
        Frame *f = zwlr_screencopy_manager_v1_capture_output_region(
            manager, 0, output, a[0], a[1], a[2], a[3]);
        if (!f || zwlr_screencopy_frame_v1_add_listener(f, &listener, NULL)) return 2;
        while (!stamp)
            if (wl_display_dispatch(d) < 0) return 2;
        zwlr_screencopy_frame_v1_destroy(f);
        send_frame();
    }
    wl_display_disconnect(d);
    return 0;
}
