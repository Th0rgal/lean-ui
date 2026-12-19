"""Compare pixels across resize and restore. Run outside the checkout with two window paths."""
import argparse
import json
import sys
from pathlib import Path

from PIL import Image, ImageChops

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "vm-lab"))
from typing_lab import MODES, capture, key_frame, matches, require, rings, session, startup_ready, synced_frames, view, wait


def exercise(binary, out, scale):
    out.mkdir()
    result = dict(scale120=scale)
    with session(out, binary, scale, "lavapipe", result) as (run, app, focus, inject, processes, _):
        wait(lambda: startup_ready(out), *processes)
        cursor = len(synced_frames(out))
        initial_height = MODES[scale][1] * 120 // scale
        initial_box, _ = view(out, result)
        # This single-line fixture has a fixed bottom inset. Sway can publish the
        # requested dimensions before Orb draws the corresponding frame.
        inset = initial_height - initial_box[1] - initial_box[3]
        for index, command in enumerate(("", "floating enable, resize set width 1450 px height 900 px, move position 0 0",
                                         "floating disable")):
            before_resize = len(wait(lambda: synced_frames(out), *processes))
            if command:
                replies = json.loads(run("swaymsg", "-r", command))
                require(replies and all(item["success"] for item in replies), "resize failed")
            size = (1450, 900) if index == 1 else tuple(v*120//scale for v in MODES[scale])

            def configured():
                node = focus()
                if not node or (node["rect"]["width"], node["rect"]["height"]) != size:
                    return False
                pairs = synced_frames(out)
                if not pairs or (command and len(pairs) <= before_resize):
                    return False
                box, text = view(out, result)
                if abs(size[1] - box[1] - box[3] - inset) > 1 or text != pairs[-1][0]:
                    return False
                image = capture(run, scale, box)[1]
                glyphs = rings(image, scale)
                if (text == "o" * (index+1) and len(glyphs) == index+1
                        and len(synced_frames(out)) == len(pairs) and view(out, result) == (box, text)):
                    return box, glyphs[0]
                return False

            box, seed = wait(configured, *processes)
            start = inject()
            draft = "o" * (index+2)
            wait(lambda: matches(capture(run, scale, box)[1], scale, seed, len(draft)), *processes)
            cursor, _ = wait(lambda: key_frame(out, cursor, draft, start), *processes)
            require(view(out, result) == (box, draft) and focus(), "draft or focus mismatch")
            run("grim", "-s", str(scale/120), out / f"{index}.png")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    for scale in MODES:
        folders = [Path(f"resize-{name}-{scale}").resolve() for name in ("main", "candidate")]
        for binary, folder in zip((args.baseline, args.candidate), folders):
            exercise(binary.resolve(), folder, scale)
        for index in range(3):
            a, b = [Image.open(folder / f"{index}.png").convert("RGB") for folder in folders]
            require(a.size == b.size and ImageChops.difference(a, b).getbbox() is None,
                    f"pixel mismatch at scale {scale} step {index}")
        print(f"scale120={scale} work_units=3 error_count=0")
