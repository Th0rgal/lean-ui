#!/usr/bin/env python3
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile
import time

from PIL import Image, ImageChops


HERE = Path(__file__).resolve().parent


def wait_for(probe, processes, timeout=30):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        for process in processes:
            if process.poll() is not None:
                raise RuntimeError(f"{process.args[0]} exited {process.returncode}; see logs")
        if result := probe():
            return result
        time.sleep(0.1)
    raise TimeoutError("Wayland readiness check timed out; see logs")


def stop(process):
    if process and process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--protocol", type=Path, required=True)
    parser.add_argument("--app", type=Path, required=True)
    parser.add_argument("--webview-bin", type=Path)
    parser.add_argument("--wpe-wrapper", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    if out.is_relative_to(HERE.parent):
        parser.error("--out must be outside the repository")
    if args.wpe_wrapper and not args.webview_bin:
        parser.error("--wpe-wrapper requires --webview-bin")
    out.mkdir(parents=True, exist_ok=True)
    runtime = Path(tempfile.mkdtemp(prefix="run-", dir=out))
    env = dict(os.environ, XDG_RUNTIME_DIR=str(runtime), TMPDIR=str(runtime),
               WLR_BACKENDS="headless", WLR_HEADLESS_OUTPUTS="1", WLR_RENDERER="pixman",
               WLR_LIBINPUT_NO_DEVICES="1")
    for key in ("SWAYSOCK", "WAYLAND_DISPLAY", "WAYLAND_SOCKET", "DISPLAY"):
        env.pop(key, None)

    def run(*command):
        return subprocess.check_output(command, env=env)

    header = out / "wlr-virtual-pointer-client-protocol.h"
    code = out / "wlr-virtual-pointer-protocol.c"
    pointer = out / "virtual-pointer"
    run("wayland-scanner", "client-header", args.protocol, header)
    run("wayland-scanner", "private-code", args.protocol, code)
    flags = shlex.split(run("pkg-config", "--cflags", "--libs", "wayland-client").decode())
    run("cc", "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-I", out,
        HERE / "virtual_pointer.c", code, "-o", pointer, *flags)

    config = out / "sway.conf"
    config.write_text("output HEADLESS-1 mode 2560x1600 scale 1.6 bg #202830 solid_color\n"
                      "input * xkb_layout us\ninput * xkb_variant intl\n"
                      "input * scroll_factor 0.5\n"
                      "default_border none\nfocus_follows_mouse no\nxwayland disable\n")
    app = None
    input_device = None
    with ((out / "sway.log").open("wb") as sway_log, (out / "app.log").open("wb") as app_log,
          (out / "pointer.log").open("wb") as pointer_log):
        sway = subprocess.Popen(["sway", "-d", "-c", config], env=env,
                                stdout=sway_log, stderr=subprocess.STDOUT)
        try:
            socket = wait_for(lambda: next(runtime.glob("wayland-*"), None), [sway])
            env["WAYLAND_DISPLAY"] = socket.name.removesuffix(".lock")
            env["SWAYSOCK"] = str(wait_for(lambda: next(runtime.glob("sway-ipc.*.sock"), None), [sway]))
            outputs = json.loads(run("swaymsg", "-t", "get_outputs"))
            mode = next(output for output in outputs if output["name"] == "HEADLESS-1")
            if (mode["current_mode"]["width"], mode["current_mode"]["height"]) != (2560, 1600):
                raise AssertionError(mode)
            if abs(mode["scale"] - 1.6) > 0.005 or (mode["rect"]["width"], mode["rect"]["height"]) != (1600, 1000):
                raise AssertionError(mode)
            run("grim", "-s", "1.6", "-o", "HEADLESS-1", out / "desktop.png")
            input_device = subprocess.Popen([pointer], env=env, stdin=subprocess.PIPE, text=True,
                                            stdout=pointer_log, stderr=subprocess.STDOUT)
            app_env = dict(env, WAYLAND_DEBUG="client") if env.get("WAVE0_WAYLAND_DEBUG") else env
            app = subprocess.Popen([args.app, "--live", "--width", "1600", "--height", "1000", "--scale120", "192"],
                                   env=app_env, stdout=app_log, stderr=subprocess.STDOUT)

            def window():
                tree = json.loads(run("swaymsg", "-t", "get_tree"))
                nodes = [tree]
                while nodes:
                    node = nodes.pop()
                    if node.get("shell") == "xdg_shell" and node.get("pid") == app.pid:
                        return node
                    nodes.extend(node.get("nodes", []) + node.get("floating_nodes", []))
                return None

            surface = wait_for(window, [sway, app])
            run("swaymsg", f"[con_id={surface['id']}] fullscreen enable")

            def frame_changed():
                run("grim", "-s", "1.6", "-o", "HEADLESS-1", out / "application.png")
                with Image.open(out / "desktop.png") as desktop, Image.open(out / "application.png") as frame:
                    if frame.size != (2560, 1600) or desktop.size != frame.size:
                        raise AssertionError((desktop.size, frame.size))
                    return ImageChops.difference(desktop.convert("RGB"), frame.convert("RGB")).getbbox()

            changed = wait_for(frame_changed, [sway, app])
            def sample(name, expected):
                run("grim", "-s", "1.6", "-o", "HEADLESS-1", out / name)
                with Image.open(out / name) as frame:
                    observed = frame.convert("RGB").getpixel((250, 250))
                    return observed if observed == expected else None

            input_device.stdin.write("400 400\n")
            input_device.stdin.flush()
            left = wait_for(lambda: sample("pointer-a.png", (24, 64, 100)), [sway, app, input_device])
            input_device.stdin.write("900 600 0.75\n")
            input_device.stdin.flush()
            right = wait_for(lambda: sample("pointer-b.png", (160, 64, 100)), [sway, app, input_device])
            with Image.open(out / "pointer-a.png") as first, Image.open(out / "pointer-b.png") as second:
                pointer_change = ImageChops.difference(first.convert("RGB"), second.convert("RGB")).getbbox()
            if pointer_change is None:
                raise AssertionError("No framebuffer change after virtual pointer input")
            result = {"mode": mode, "window": surface["name"], "application_pixel_diff": changed,
                      "input_pixel_diff": pointer_change, "input_pixel_samples": [left, right],
                      "scroll_oracle": {"injected_finger_delta_px": 0.75, "received_delta_px": 0.375},
                      "input_config": {"layout": "us", "variant": "intl", "scroll_factor": 0.5}}
            (out / "tier1.json").write_text(json.dumps(result, indent=2) + "\n")
            print(json.dumps(result), flush=True)
            if args.webview_bin:
                repro = [HERE / "repro_live_bugs.py", "--out", out / "wisiwis",
                         "--lean-bin", args.app, "--webview-bin", args.webview_bin]
                if args.wpe_wrapper:
                    repro.extend(("--wpe-wrapper", args.wpe_wrapper))
                subprocess.run(repro, env=env, check=True)
        finally:
            stop(app)
            if input_device:
                input_device.stdin.close()
                stop(input_device)
            stop(sway)
            shutil.rmtree(runtime, ignore_errors=True)


if __name__ == "__main__":
    main()
