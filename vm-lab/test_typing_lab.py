import json
import tempfile
import unittest
from pathlib import Path

from PIL import Image, ImageDraw

from typing_lab import associate, focused, matches, rings, summarize


class TypingLab(unittest.TestCase):
    def test_only_next_glyph(self):
        im = Image.new("L", (80, 18), 30)
        draw = ImageDraw.Draw(im)
        draw.ellipse((2, 6, 9, 13), outline=215, width=2)
        seed, = rings(im, 120)
        self.assertFalse(matches(im, 120, seed, 2))
        draw.rectangle((11, 0, 12, 17), fill=215)
        self.assertFalse(matches(im, 120, seed, 2))  # blink
        draw.rectangle((11, 0, 12, 17), fill=30)
        for x, y, filled in [(12, 6, True), (12, 9, False), (50, 6, False), (12, 6, False)]:
            frame = im.copy()
            ImageDraw.Draw(frame).ellipse((x, y, x+7, y+7), outline=215,
                                          fill=215 if filled else None, width=2)
            self.assertEqual(matches(frame, 120, seed, 2), (x, y, filled) == (12, 6, False))
        self.assertFalse(matches(frame, 120, seed, 3))

    def test_stats(self):
        with tempfile.TemporaryDirectory() as tmp:
            stats = Path(tmp) / "stats"
            header = "t_ms poll_us render_us since_prev_us damage_px extra\n"
            stats.write_text(header + "15 1 4 200 3 6\n")
            self.assertEqual(associate(stats, 15500000, 17000000)[0]["extra"], 6)
            event = dict(event="frame", monotonic_ns=20, render_us=3)
            stats.write_text(json.dumps(event) + "\n")
            self.assertEqual(associate(stats, 19, 21), [event])
            for bad in ["", header, header+"15 1\n", json.dumps(event), "garbage"]:
                stats.write_text(bad)
                with self.assertRaises((RuntimeError, ValueError)):
                    associate(stats, 30, 40)

    def test_percentiles(self):
        rows = [dict(cpu_ms=1, latency_ms=i) for i in range(50, 0, -1)]
        with self.assertRaises(RuntimeError):
            summarize(rows[1:])
        result = summarize(rows)
        self.assertEqual((result["p50_ms"], result["p95_ms"], result["cpu_ms"]), (25, 48, 50))

    def test_focus(self):
        node = dict(pid=3, focused=True, visible=True)
        self.assertIs(focused(dict(nodes=[node]), 3), node)
        self.assertIsNone(focused(node, 4))
        self.assertIsNone(focused(dict(node, focused=False), 3))


if __name__ == "__main__":
    unittest.main()
