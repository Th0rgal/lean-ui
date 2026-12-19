"""Run directly for unit tests, or pass WINDOW OUT for the two live runs."""
import json
import os
import resource
import sys
import tempfile
import time
import unittest
from contextlib import contextmanager
from pathlib import Path
from unittest.mock import patch

from PIL import Image

import typing_capture as client
import typing_lab as lab


class CaptureTest(unittest.TestCase):
    def test_geometry(self):
        for s in (120, 192):
            area, crop = client.region(s, (7, 18, 19, 9))
            self.assertEqual(area, (5, 15, 25, 15))
            self.assertEqual(crop, tuple(round(i*s/120) for i in (2, 3, 21, 12)))
        with self.assertRaises(ValueError):
            client.region(120, (0, 0, 0, 1))

    def test_dead_or_stalled(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(client, "TIMEOUT", .2):
            exe = Path(tmp) / "typing-capture"
            for action, error in [("exit 2", RuntimeError), ("printf R; exec sleep 4", TimeoutError)]:
                exe.write_text("#!/bin/sh\n" + action + "\n")
                exe.chmod(0o700)
                with self.assertRaises(error):
                    with client.capture_client({"WAYLAND_DISPLAY": "test", "PATH": os.environ["PATH"]}, exe, 120,
                                               (0, 0, 5, 5)) as observe:
                        observe()


def reference(path, scale, box):
    x, y, w, h = box
    with Image.open(path) as im:
        return im.crop(tuple(round(v*scale/120) for v in (x, y, x+w, y+h))).convert("L")


def cost(factory, expected, count=60):
    def cpu():
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        return time.process_time() + usage.ru_utime + usage.ru_stime

    before = cpu()
    times = []
    with factory() as get:
        for _ in range(count):
            start = time.monotonic_ns()
            stamp, image = get()
            end = time.monotonic_ns()
            if not start <= stamp <= end or image != expected:
                raise RuntimeError("seed reference mismatch")
            times.append((end-start)/1e6)
    return dict(cpu_ms=(cpu()-before)*1000/count, elapsed_ms=times)


def live(binary, out, scale):
    out.mkdir()
    original = lab.session
    costs = {}

    @contextmanager
    def instrument(*args):
        with original(*args) as session:
            run = session[0]
            env = dict(os.environ)
            env.pop("WAYLAND_SOCKET", None)
            for name in ("XDG_RUNTIME_DIR", "WAYLAND_DISPLAY"):
                env[name] = run("printenv", name).decode().strip()
            box, _ = lab.view(out, dict(scale120=scale))
            with client.capture_client(env, binary, scale, box) as get:
                lab.wait(lambda: len(lab.rings(get()[1], scale)) == 1, session[1])
            run("grim", "-s", str(scale/120), out / "reference.png")
            expected = reference(out / "reference.png", scale, box)
            odd = (box[0]+1, box[1]+1, box[2]-2, box[3]-2)
            with client.capture_client(env, binary, scale, odd) as get:
                if get()[1] != reference(out / "reference.png", scale, odd):
                    raise RuntimeError("unaligned crop mismatch")
            with unittest.TestCase().assertRaises(RuntimeError):
                with client.capture_client(env, binary, scale, (0, 0, 2000, 50)) as get:
                    get()

            @contextmanager
            def grim():
                yield lambda: lab.capture(run, scale, box)

            old = lab.capture(run, scale, box)[1]
            if old != expected.crop((0, 0, old.width, old.height)):
                raise RuntimeError("legacy crop mismatch")
            costs["grim"] = cost(grim, old)
            costs["client"] = cost(lambda: client.capture_client(env, binary, scale, box), expected)
            yield session
            if (Image.open(out / "seed.png").copy() != reference(out / "initial.png", scale, box)
                    or Image.open(out / "key-53.png").copy() != reference(out / "final.png", scale, box)):
                raise RuntimeError("full screenshot mismatch")

    result = dict(scale120=scale, peak_rss_kib=None, observer="screencopy")
    with patch.object(lab, "session", instrument):
        lab.measure(out, binary, scale, "lavapipe", 3, result)
    (out / "comparison.json").write_text(json.dumps(dict(result=result, costs=costs)))


if __name__ == "__main__":
    if len(sys.argv) == 3:
        for scale in (120, 192):
            live(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()/str(scale), scale)
    else:
        unittest.main()
