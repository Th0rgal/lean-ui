#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <wayland-client.h>
#include "wlr-virtual-pointer-client-protocol.h"

static struct zwlr_virtual_pointer_manager_v1 *manager;

static void add_global(void *data, struct wl_registry *registry, uint32_t name,
                       const char *interface, uint32_t version) {
    (void)data;
    (void)version;
    if (!strcmp(interface, zwlr_virtual_pointer_manager_v1_interface.name))
        manager = wl_registry_bind(registry, name, &zwlr_virtual_pointer_manager_v1_interface, 1);
}

static void remove_global(void *data, struct wl_registry *registry, uint32_t name) {
    (void)data;
    (void)registry;
    (void)name;
}

int main(void) {
    struct wl_display *display = wl_display_connect(NULL);
    if (!display) return 2;
    struct wl_registry *registry = wl_display_get_registry(display);
    const struct wl_registry_listener listener = { add_global, remove_global };
    wl_registry_add_listener(registry, &listener, NULL);
    if (wl_display_roundtrip(display) < 0 || !manager) {
        fputs("zwlr_virtual_pointer_manager_v1 unavailable\n", stderr);
        return 2;
    }
    struct zwlr_virtual_pointer_v1 *pointer =
        zwlr_virtual_pointer_manager_v1_create_virtual_pointer(manager, NULL);
    if (wl_display_roundtrip(display) < 0) return 2;
    char command[128];
    int status = 0;
    while (fgets(command, sizeof command, stdin)) {
        unsigned int x, y;
        double scroll;
        int fields = sscanf(command, "%u %u %lf", &x, &y, &scroll);
        if (fields < 2 || x > 1600 || y > 1000) return 2;
        struct timespec now;
        clock_gettime(CLOCK_MONOTONIC, &now);
        uint32_t stamp = now.tv_sec * 1000ULL + now.tv_nsec / 1000000;
        zwlr_virtual_pointer_v1_motion_absolute(pointer, stamp, x, y, 1600, 1000);
        zwlr_virtual_pointer_v1_frame(pointer);
        if (fields == 3) {
            zwlr_virtual_pointer_v1_axis_source(pointer, WL_POINTER_AXIS_SOURCE_FINGER);
            zwlr_virtual_pointer_v1_axis(pointer, stamp, WL_POINTER_AXIS_VERTICAL_SCROLL,
                                         wl_fixed_from_double(scroll));
            zwlr_virtual_pointer_v1_frame(pointer);
        }
        status = wl_display_roundtrip(display);
        if (status < 0) break;
    }
    zwlr_virtual_pointer_v1_destroy(pointer);
    zwlr_virtual_pointer_manager_v1_destroy(manager);
    wl_registry_destroy(registry);
    wl_display_flush(display);
    wl_display_disconnect(display);
    return status < 0 ? 2 : 0;
}
