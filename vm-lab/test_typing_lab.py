import os
import tempfile
import unittest
from pathlib import Path

from PIL import Image, ImageDraw

from typing_lab import associate, driver_info, focused, matches, memory, rings, summarize, view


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

    base = "t_ms poll_us render_us since_prev_us damage_px"
    stages = "pump_us view_us shape_us layout_us scene_us vk_record_us vk_present_us cpu_pct t_ns"

    def read_stats(self, data):
        with tempfile.TemporaryDirectory() as tmp:
            stats = Path(tmp) / "stats"
            stats.write_text(data)
            return associate(stats, 15_500_000, 15_600_000)

    def test_legacy_stats(self):
        row, = self.read_stats(self.base + "\n15 1 4 200 3\n")
        self.assertEqual(row["damage_px"], 3)
        for field in self.stages.split():
            self.assertIsNone(row[field])

    def test_present_ns_boundaries(self):
        header = self.base + " " + self.stages + "\n"
        values = "15 1 4 200 3 6 7 8 9 10 11 12 183.5 "
        stamps = [15499999, 15500000, 15600000, 15600001]
        rows = self.read_stats(header + "".join(values + str(t) + "\n" for t in stamps))
        self.assertEqual([r["t_ns"] for r in rows], stamps[1:3])
        self.assertEqual([rows[0][f] for f in self.stages.split()[:-1]],
                         [6, 7, 8, 9, 10, 11, 12, 183.5])
        with self.assertRaises(RuntimeError):
            self.read_stats(header + values + "15499999\n")

    def test_bad_stats(self):
        header = self.base + " " + self.stages + "\n"
        values = "15 1 4 200 3 6 7 8 9 10 11 12 "
        for bad in ["", header, self.base + " extra\n15 1 4 200 3 6\n", "garbage\n",
                    header + "15 1 4 200 3\n", header + values + "nan 15500000\n",
                    header + values + "2 15500000", self.base + "\n15 -1 4 200 3\n",
                    self.base + "\n15 1 4 200 3\n14 1 4 200 3\n"]:
            with self.subTest(data=bad), self.assertRaises((RuntimeError, ValueError)):
                self.read_stats(bad)

    def test_driver_for_selected_device(self):
        first = "GPU0:\n deviceName = A\n driverName = iris\n driverVersion = 2\n"
        second = "GPU1:\n deviceName = B\n driverName = llvmpipe\n driverVersion = 25.2.8\n"
        self.assertEqual(driver_info(first + second, "B"), "llvmpipe 25.2.8")
        with self.assertRaises(RuntimeError):
            driver_info(first, "B")
        with self.assertRaises(RuntimeError):
            driver_info(first + second.replace("= B", "= A"), "A")

    def test_loaded_history_and_scale(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            result = dict(scale120=192)
            for turns, scale in [(4, 192), (1000, 120), (1000, 192)]:
                (out / "app.log").write_text(f"view 64 128 192 256 {turns} {scale} o\n")
                if (turns, scale) == (1000, 192):
                    self.assertEqual(view(out, result), ((1, 2, 3, 4), "o"))
                else:
                    with self.assertRaises(RuntimeError):
                        view(out, result)
                self.assertEqual((result["turns"], result["app_scale120"]), (turns, scale))

    def test_rss(self):
        counters = memory(os.getpid())
        self.assertGreater(counters["rss_kib"], 0)
        self.assertGreaterEqual(counters["peak_rss_kib"], counters["rss_kib"])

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
