"""Measure Orb compositor-visible typing on a private Sway seat."""
import argparse
import io
import json
from math import ceil, isfinite
import os
import re
import select
import subprocess as sp
import tempfile
import time
from contextlib import contextmanager, ExitStack
from pathlib import Path
from time import monotonic_ns as now

from PIL import Image

MODES = {120: (1920, 1200), 192: (2560, 1600)}
KEYS = 50


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def live(*processes):
    for proc in processes:
        require(proc.poll() is None, f"{proc.args[0]} exited {proc.returncode}, see logs")


def wait(probe, *processes):
    deadline = now() + 30_000_000_000
    while now() < deadline:
        live(*processes)
        if result := probe():
            return result
        time.sleep(.05)
    raise TimeoutError("readiness timeout")


def stop(proc):
    if proc.poll() is None:
        proc.terminate()
        try:
            proc.wait(timeout=3)
        except sp.TimeoutExpired:
            proc.kill()
            proc.wait()


def focused(tree, pid):
    if tree.get("pid") == pid and tree.get("focused") and tree.get("visible"):
        return tree
    return next((found for child in tree.get("nodes", []) + tree.get("floating_nodes", [])
                 if (found := focused(child, pid))), None)


@contextmanager
def session(out, binary, scale, gpu, result):
    width, height = MODES[scale]
    w, h = width * 120 // scale, height * 120 // scale
    with ExitStack() as stack:
        runtime = Path(stack.enter_context(tempfile.TemporaryDirectory(dir="/tmp")))
        env = dict(os.environ, XDG_RUNTIME_DIR=str(runtime), WLR_BACKENDS="headless",
                   WLR_HEADLESS_OUTPUTS="1", WLR_LIBINPUT_NO_DEVICES="1",
                   WLR_RENDERER="pixman" if gpu == "lavapipe" else "gles2")
        for key in ("SWAYSOCK", "WAYLAND_DISPLAY", "WAYLAND_SOCKET", "DISPLAY",
                    "I3SOCK", "LEANUI_STATS", "WAYLAND_DEBUG", "VK_DRIVER_FILES",
                    "VK_ICD_FILENAMES", "VK_ADD_DRIVER_FILES"):
            env.pop(key, None)
        if gpu == "lavapipe":
            icd = next(Path("/usr/share/vulkan/icd.d").glob("lvp_icd*.json"), None)
            require(icd, "missing lavapipe ICD")
            env["VK_DRIVER_FILES"] = env["VK_ICD_FILENAMES"] = str(icd)

        def run(*cmd):
            return sp.check_output(cmd, env=env, timeout=5)

        def launch(name, cmd, **extra):
            log = stack.enter_context((out / name).open("wb"))
            proc = sp.Popen(cmd, stdout=log, stderr=sp.STDOUT, env=dict(env, **extra))
            stack.callback(stop, proc)
            return proc

        config = out / "sway.conf"
        config.write_text(f"output HEADLESS-1 mode {width}x{height} scale {scale/120}\n"
                          "default_border none\nfocus_follows_mouse no\nxwayland disable\n"
                          "input * xkb_layout us\n")
        sway = launch("sway.log", ["sway", "-c", config])
        for key, pattern in [("WAYLAND_DISPLAY", "wayland-*"), ("SWAYSOCK", "sway-ipc.*.sock")]:
            env[key] = str(wait(lambda: next((p for p in runtime.glob(pattern)
                                             if p.is_socket()), None), sway))
        outputs = run("swaymsg", "-rt", "get_outputs")
        (out / "outputs.json").write_bytes(outputs)
        mode, = json.loads(outputs)
        require(mode["name"] == "HEADLESS-1" and mode["active"] and
                (mode["current_mode"]["width"], mode["current_mode"]["height"]) == (width, height)
                and abs(mode["scale"] - scale/120) < .001 and
                (mode["rect"]["width"], mode["rect"]["height"]) == (w, h), "wrong output")
        result["effective_scale"] = mode["scale"]
        keyboard = sp.Popen([binary.parent / "typing-keyboard"], env=env,
                            stdin=sp.PIPE, stdout=sp.PIPE)
        stack.callback(keyboard.stdin.close)
        stack.callback(keyboard.stdout.close)
        stack.callback(stop, keyboard)

        def reply():
            require(select.select([keyboard.stdout], [], [], 5)[0], "keyboard timeout")
            return keyboard.stdout.readline().strip()

        require(reply() == b"ready", "keyboard startup failed")

        def inject():
            keyboard.stdin.write(b"o")
            keyboard.stdin.flush()
            return int(reply())

        app = launch("app.log", [binary, str(w), str(h), str(scale)],
                     LEANUI_STATS=str(out / "stats"), ORB_LEANUI_GPU="instanced" if gpu == "hardware" else gpu)

        def focus():
            live(sway, app, keyboard)
            return focused(json.loads(run("swaymsg", "-rt", "get_tree")), app.pid)

        window = wait(focus, sway, app, keyboard)
        require(window["rect"] == mode["rect"], "wrong window size")
        def observer(box):
            if result.get("observer") == "screencopy":
                from typing_capture import capture_client
                return stack.enter_context(capture_client(env, binary, scale, box))
            return lambda: capture(run, scale, box)

        yield run, app, focus, inject, (sway, app, keyboard), observer


BASE_FIELDS = "t_ms poll_us render_us since_prev_us damage_px".split()
FRAME_FIELDS = BASE_FIELDS + (
    "pump_us view_us shape_us layout_us scene_us vk_record_us vk_present_us cpu_pct t_ns"
).split()
# Orb's custom view does not forward the Kit widget probe. The process CPU
# clock can be unavailable, including on the first frame. CPU frames have no
# Vulkan timings. Enforce the lab's backend separately from decoding the log.
OPTIONAL_FIELDS = {"shape_us", "layout_us", "scene_us", "cpu_pct", "vk_record_us", "vk_present_us"}


def frames(path):
    yield from parse_frames(path.read_text())


def parse_frames(data):
    require(data.endswith("\n"), "incomplete LEANUI_STATS")
    header, *rows = data.splitlines()
    fields = header.split()
    require(fields in (BASE_FIELDS, FRAME_FIELDS), "unknown LEANUI_STATS header")
    require(rows, "empty LEANUI_STATS")
    previous = -1
    for line in rows:
        record = dict.fromkeys(FRAME_FIELDS)
        for field, value in zip(fields, line.split(), strict=True):
            if value == "NA" and field in OPTIONAL_FIELDS:
                continue
            if field == "cpu_pct":
                require(re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", value), "invalid cpu_pct")
                record[field] = float(value)
                require(isfinite(record[field]), "non-finite cpu_pct")
            else:
                require(value.isascii() and value.isdecimal(), f"invalid {field}")
                record[field] = int(value)
        stamp = record["t_ns"]
        if fields == BASE_FIELDS:
            stamp = record["t_ms"] * 1_000_000
        else:
            require(stamp > 0 and stamp // 1_000_000 == record["t_ms"],
                    "invalid or inconsistent presentation timestamp")
        require(stamp >= previous, "out-of-order LEANUI_STATS")
        previous = stamp
        yield stamp, record


def associate(path, start, end, *, require_vulkan=False):
    # Only the legacy timestamp represents a truncated millisecond interval.
    matched = [r for t, r in frames(path)
               if start - (999_999 if r["t_ns"] is None else 0) <= t <= end]
    require(matched, "no LEANUI_STATS in key interval")
    if require_vulkan:
        for row in matched:
            if row["t_ns"] is not None:
                require(row["vk_record_us"] is not None and row["vk_present_us"] is not None,
                        "missing Vulkan timings in vkInstanced run")
    return matched


def view_attempts(data):
    """Keep the last attempt per presentation. Old logs have no retry metadata."""
    attempts = []
    numbered = None
    for line in data.splitlines():
        if not line.startswith("view "):
            continue
        fields = line.split()
        require(len(fields) in (8, 9), "invalid view log")
        current = len(fields) == 9
        require(numbered is None or numbered == current, "mixed view formats")
        numbered = current
        slot = int(fields[-2]) if numbered else len(attempts) + 1
        require(slot > 0 and slot in (len(attempts), len(attempts)+1), "invalid presentation slot")
        if slot == len(attempts):
            attempts[-1] = fields
        else:
            attempts.append(fields)
    return attempts


def synced_frames(out):
    """A slot becomes visible to the observer only after its stats row is flushed."""
    data = (out / "app.log").read_text()
    path = out / "stats"
    if not data.endswith("\n") or not path.exists():
        return []
    drafts = [fields[-1] for fields in view_attempts(data)]
    stats = path.read_text()
    if not drafts or not stats.endswith("\n") or stats.count("\n") < 2:
        return []
    rows = list(parse_frames(stats))
    if len(rows) != len(drafts):
        return []
    return list(zip(drafts, rows))


def startup_ready(out):
    pairs = synced_frames(out)
    if not pairs or any(draft != "o" for draft, _ in pairs):
        return False
    return now() - pairs[-1][1][0] >= 1_000_000_000


def key_frame(out, cursor, draft, start):
    pairs = synced_frames(out)
    if len(pairs) <= cursor:
        return None
    for index, (text, (stamp, row)) in enumerate(pairs[cursor:], cursor):
        if text != draft:
            continue
        slack = 999_999 if row["t_ns"] is None else 0
        require(stamp + slack >= start and stamp <= now(), "invalid key frame time")
        if row["t_ns"] is not None:
            require(row["vk_record_us"] is not None and row["vk_present_us"] is not None,
                    "missing Vulkan timings in vkInstanced run")
        return index + 1, row
    return None


def cpu_ticks(pid):
    fields = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()
    return int(fields[11]) + int(fields[12])


def summarize(samples):
    latencies = sorted(s["latency_ms"] for s in samples)
    require(len(samples) == KEYS, "incomplete run")
    cpu_ms = sum(s["cpu_ms"] for s in samples)
    # Older archived runs used the visual interval as an approximation.
    elapsed = sum(s.get("cpu_wall_ms", s["latency_ms"]) for s in samples)
    require(elapsed > 0, "empty CPU interval")
    return dict(work_units=len(samples), error_count=0, p50_ms=latencies[ceil(.50*KEYS)-1],
                p95_ms=latencies[ceil(.95*KEYS)-1], cpu_ms=cpu_ms,
                cpu_pct=100 * cpu_ms / elapsed)


def capture(run, scale, box):
    x, y, w, h = box
    # Align to five logical pixels so fractional crops have integral device edges.
    left, top = x - x % 5, y - y % 5
    width = ((x + w - left + 4)//5)*5
    height = ((y + h - top + 4)//5)*5
    raw = run("grim", "-s", str(scale/120), "-g", f"{left},{top} {width}x{height}", "-t", "ppm", "-")
    stamp = now()
    image = Image.open(io.BytesIO(raw)).convert("L")
    require(image.size == (round(width*scale/120), round(height*scale/120)), "wrong capture size")
    return stamp, image.crop(tuple(round(v*scale/120) for v in
                                   (x-left, y-top, x+w-left, y+h-top)))


def rings(image, scale):
    """Segment bright ink in the single-line draft. Omit a narrow trailing caret."""
    mask = image.point(lambda v: 255 if v >= 145 else 0)
    columns = mask.getprojection()[0]
    # A full-height caret can touch the final ring. Remove only a solid,
    # narrow terminal bar taller than the largest accepted glyph.
    bounds = mask.getbbox()
    if bounds:
        right = bounds[2]
        start = right
        while start > 0:
            stripe = mask.crop((start-1, 0, start, mask.height))
            extent = stripe.getbbox()
            if not extent or extent[3]-extent[1] <= 14*scale/120:
                break
            if stripe.crop(extent).getextrema()[0] != 255:
                break
            start -= 1
        if 0 < right-start <= ceil(1.5*scale/120):
            columns[start:right] = [0] * (right-start)
    boxes = []
    left = None
    for x, ink in enumerate(columns + [0]):
        if ink and left is None:
            left = x
        if not ink and left is not None:
            part = mask.crop((left, 0, x, mask.height))
            _, top, width, bottom = part.getbbox()
            if width <= ceil(1.5*scale/120) and not any(columns[x:]):
                break
            if not (4 <= width <= 16*scale/120 and 5 <= bottom-top <= 14*scale/120):
                return []
            tile = part.crop((0, top, width, bottom)).resize((9, 9))
            # A dark counter surrounded on all four sides by strokes.
            sides = [(4, 0, 5, 2), (4, 7, 5, 9), (0, 4, 2, 5), (7, 4, 9, 5)]
            if (tile.crop((3, 3, 6, 6)).getextrema()[1] > 90 or
                    any(tile.crop(side).getextrema()[1] < 120 for side in sides)):
                return []
            boxes.append((left, top, x, bottom, tile.tobytes()))
            left = None
    return boxes


def matches(image, scale, seed, count):
    boxes = rings(image, scale)
    if not boxes or len(boxes) != count or boxes[0] != seed:
        return False
    for prev, box in zip(boxes, boxes[1:]):
        x, y, right, bottom, tile = box
        if not (1 <= x-prev[2] <= 4*scale/120 and y == seed[1] and bottom == seed[3]
                and abs(right-x-(seed[2]-seed[0])) <= 2
                and sum(abs(a-b) for a, b in zip(tile, seed[4])) <= 81*60):
            return False
    return True


def driver_info(summary, device, *, hardware=False):
    # Use the device selected by LeanUI, even if it is not the first ICD.
    matches = set()
    for block in re.split(r"^GPU[0-9]+:", summary, flags=re.MULTILINE)[1:]:
        props = dict(line.strip().split("=", 1) for line in block.splitlines() if "=" in line)
        props = {k.strip(): v.strip() for k, v in props.items()}
        if props.get("deviceName") == device:
            matches.add((props.get("driverName"), props.get("driverVersion"),
                         props.get("apiVersion"), props.get("driverInfo"), props.get("deviceType")))
    require(len(matches) == 1, "missing or ambiguous Vulkan driver")
    name, version, api, info, kind = matches.pop()
    require(name and version and api, "incomplete Vulkan driver information")
    if hardware:
        require(kind in ("PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU", "PHYSICAL_DEVICE_TYPE_DISCRETE_GPU",
                         "VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU", "VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU"),
                "hardware run requires an identified physical GPU")
    return dict(driver=f"{name} {version}", driver_version=version, driver_info=info,
                vulkan_api_version=api, device_type=kind)


def memory(pid):
    fields = {}
    for line in Path(f"/proc/{pid}/status").read_text().splitlines():
        if line.startswith(("VmRSS:", "VmHWM:")):
            key, value, unit = line.split()
            require(unit == "kB" and int(value) > 0, "invalid memory counter")
            fields[key] = int(value)
    return dict(rss_kib=fields["VmRSS:"], peak_rss_kib=fields["VmHWM:"])


def update_memory(result, usage):
    # A later /proc reading can fall below an earlier sample. Include warmups.
    result["rss_kib"] = usage["rss_kib"]
    result["peak_rss_kib"] = max(result["peak_rss_kib"] or 0, usage["rss_kib"],
                                 usage["peak_rss_kib"])


def view(out, result):
    fields = view_attempts((out / "app.log").read_text())[-1]
    _, x, y, w, h, turns, scale, *_, text = fields
    result.update(turns=int(turns), app_scale120=int(scale))
    require(result["turns"] == 1000 and result["app_scale120"] == result["scale120"],
            "incomplete history or wrong app scale")
    return tuple(int(i)//64 for i in [x, y, w, h]), text


def measure(out, binary, scale, gpu, warmup, result):
    samples = []
    with session(out, binary, scale, gpu, result) as (run, app, focus, inject, processes, observer):
        device = next(r[7:] for r in (out / "app.log").read_text().splitlines()
                      if r.startswith("device "))
        require(bool(device) and ("llvmpipe" in device.lower()) == (gpu == "lavapipe"),
                "unexpected Vulkan device")
        result["device"] = device
        update_memory(result, memory(app.pid))
        summary = run("vulkaninfo", "--summary").decode()
        (out / "vulkaninfo.txt").write_text(summary)
        # Typing.lean emits the device only after verifying the active backend.
        result.update(renderer="vkInstanced", compositor=run("sway", "--version").decode().strip(),
                      **driver_info(summary, device, hardware=gpu == "hardware"))
        box, draft = view(out, result)
        require(draft == "o" and box[1] > MODES[scale][1]*120/scale*.8, "wrong initial draft")
        observe = observer(box)
        wait(lambda: len(rings(observe()[1], scale)) == 1, *processes)
        run("grim", "-s", str(scale/120), out / "initial.png")
        _, initial = observe()
        initial.save(out / "seed.png")
        seed, = rings(initial, scale)
        require(seed[0] < 8*scale/120, "unexpected seed position")
        wait(lambda: startup_ready(out), *processes)
        cursor = len(synced_frames(out))
        hz = os.sysconf("SC_CLK_TCK")
        with (out / "keys.jsonl").open("x") as raw:
            for index in range(1, warmup + KEYS + 1):
                require(focus(), "lost focus")
                cpu_start = now()
                before = cpu_ticks(app.pid)
                start = inject()
                draft += "o"
                attempts = 0
                while True:
                    live(*processes)
                    end, image = observe()
                    attempts += 1
                    if end-start > 5_000_000_000:
                        image.save(out / "timeout.png")
                        raise TimeoutError(f"no matching glyph for key {index}")
                    if matches(image, scale, seed, len(draft)):
                        break
                after = cpu_ticks(app.pid)
                cpu_end = now()
                cursor, row = wait(lambda: key_frame(out, cursor, draft, start), *processes)
                require(end > start and view(out, result) == (box, draft) and focus(), "draft/focus mismatch")
                usage = memory(app.pid)
                update_memory(result, usage)
                image.save(out / f"key-{index}.png")
                sample = dict(index=index, warmup=index <= warmup, key="o", attempts=attempts,
                              injected_ns=start, observed_ns=end, latency_ms=(end-start)/1e6,
                              cpu_ticks=after-before, cpu_ms=(after-before)*1000/hz,
                              cpu_wall_ms=(cpu_end-cpu_start)/1e6, frame_number=cursor,
                              telemetry=[row], **usage)
                print(json.dumps(sample), file=raw, flush=True)
                if index > warmup:
                    samples.append(sample)
                    result["work_units"] = len(samples)
        run("grim", "-s", str(scale/120), out / "final.png")
        require(focus() and view(out, result) == (box, draft), "final draft mismatch")
        update_memory(result, memory(app.pid))
        result.update(summarize(samples), clock_ticks=hz)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--window", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--scale120", type=int, choices=MODES)
    parser.add_argument("--gpu", choices=["lavapipe", "hardware"], default="lavapipe")
    parser.add_argument("--observer", choices=["grim", "screencopy"], default="grim")
    parser.add_argument("--warmup", type=int, default=3)
    parser.add_argument("--repetitions", type=int, default=2)
    args = parser.parse_args()
    out = args.out.resolve()
    if out.is_relative_to(Path(__file__).resolve().parents[1]):
        parser.error("output must be outside checkout")
    if not 1 <= args.warmup <= 10 or args.repetitions < 1:
        parser.error("expected 1..10 warmup keys and positive repetitions")
    out.mkdir(parents=True, exist_ok=False)
    with (out / "runs.jsonl").open("x") as runs:
        for rep in range(1, args.repetitions+1):
            for scale in ([args.scale120] if args.scale120 else MODES):
                folder = out / f"{scale}-{rep}"
                folder.mkdir()
                result = dict(repetition=rep, workload="orb-native", warmup=args.warmup, observer=args.observer,
                              scale120=scale, mode=MODES[scale], gpu=args.gpu, work_units=0,
                              error_count=0, device=None, driver=None, effective_scale=None,
                              renderer=None, compositor=None, driver_version=None, driver_info=None,
                              vulkan_api_version=None, app_scale120=None, turns=None,
                              rss_kib=None, peak_rss_kib=None)
                try:
                    measure(folder, args.window.resolve(), scale, args.gpu, args.warmup, result)
                except Exception as exc:
                    result.update(error=str(exc), error_count=1)
                    print(json.dumps(result), file=runs, flush=True)
                    raise
                row = json.dumps(result)
                print(row, file=runs, flush=True)
                print(row, flush=True)
