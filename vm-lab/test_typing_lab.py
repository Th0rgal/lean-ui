import io
import os
import tempfile
import unittest
from pathlib import Path

from PIL import Image, ImageDraw

from typing_lab import associate, driver_info, focused, matches, memory, rings, summarize, update_memory, view
from typing_lab import capture, key_frame, startup_ready, view_attempts
from unittest.mock import patch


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

    def test_adjacent_caret(self):
        for scale, height, width in [(120, 18, 2), (192, 29, 3)]:
            image = Image.new("L", (48, height), 30)
            draw = ImageDraw.Draw(image)
            draw.ellipse((2, 6, 9, 13), outline=215, width=2)
            seed, = rings(image, scale)
            draw.rectangle((10, 0, 9+width, height-1), fill=215)
            self.assertTrue(matches(image, scale, seed, 1))
            self.assertFalse(matches(image, scale, seed, 2))
            draw.rectangle((10, 0, 9+width, height-1), fill=30)
            draw.ellipse((12, 6, 19, 13), outline=215, width=2)
            draw.rectangle((20, 0, 19+width, height-1), fill=215)
            self.assertTrue(matches(image, scale, seed, 2))

    def read_stats(self, data):
        with tempfile.TemporaryDirectory() as tmp:
            stats = Path(tmp) / "stats"
            stats.write_text(data)
            return associate(stats, 15_500_000, 15_600_000)

    def test_legacy_stats(self):
        row, = self.read_stats(self.base + "\n15 1 4 200 3\n")
        self.assertEqual(row["damage_px"], 3)
        for t_ms in (14, 16):
            with self.assertRaises(RuntimeError):
                self.read_stats(f"{self.base}\n{t_ms} 1 4 200 3\n")
        for field in self.stages.split():
            self.assertIsNone(row[field])

    def test_orb_missing_stages_and_cpu(self):
        header = self.base + " " + self.stages + "\n"
        values = "15 1 4 200 3 6 7 NA NA NA 0 12 "
        first, second = self.read_stats(header + values + "NA 15500000\n"
                                       + values + "183.75 15500001\n")
        for field in ("shape_us", "layout_us", "scene_us"):
            self.assertIsNone(second[field])
        self.assertIsNone(first["cpu_pct"])
        self.assertEqual(second["cpu_pct"], 183.75)
        self.assertEqual(second["vk_record_us"], 0)

    def test_cpu_and_vulkan_writer(self):
        with tempfile.TemporaryDirectory() as tmp:
            stats = Path(tmp) / "stats"
            stats.write_text(self.base + " " + self.stages + "\n"
                             "12 3 13 0 0 0 5 NA NA NA 2 5 NA 12345678\n"
                             "13 1 24 1000 0 0 8 3 0 2 NA NA 0 13345678\n")
            gpu, = associate(stats, 12345678, 12345678, require_vulkan=True)
            self.assertIsNone(gpu["cpu_pct"])
            cpu, = associate(stats, 13345678, 13345678)
            self.assertIsNone(cpu["vk_record_us"])
            self.assertIsNone(cpu["vk_present_us"])
            self.assertEqual(cpu["layout_us"], 0)
            self.assertEqual(cpu["cpu_pct"], 0)
            with self.assertRaises(RuntimeError):
                associate(stats, 13345678, 13345678, require_vulkan=True)

    def test_live_requires_each_vulkan_timer(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "app.log").write_text("view 0 0 1 1 1000 120 oo\n")
            for timers in ("NA 2", "1 NA", "NA NA", "0 0"):
                with self.subTest(timers=timers):
                    stats = out / "stats"
                    stats.write_text(self.base + " " + self.stages + "\n"
                                     f"15 1 4 200 3 6 7 NA NA NA {timers} NA 15500000\n")
                    if timers == "0 0":
                        cursor, row = key_frame(out, 0, "oo", 15_500_000)
                        self.assertEqual((cursor, row["vk_present_us"]), (1, 0))
                    else:
                        with self.assertRaisesRegex(RuntimeError, "missing Vulkan timings"):
                            key_frame(out, 0, "oo", 15_500_000)
                        with self.assertRaisesRegex(RuntimeError, "missing Vulkan timings"):
                            associate(stats, 15_500_000, 15_500_000, require_vulkan=True)

    def test_required_stats(self):
        header = self.base + " " + self.stages + "\n"
        values = "15 1 4 200 3 6 7 NA NA NA 11 12 NA 15500000".split()
        for index in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13):
            invalid = ["-1", "1.5", "1_0"]
            if index not in (7, 8, 9, 10, 11):
                invalid.append("NA")
            for bad in invalid:
                row = values.copy()
                row[index] = bad
                with self.subTest(index=index, bad=bad), self.assertRaises(RuntimeError):
                    self.read_stats(header + " ".join(row) + "\n")
        for bad in ("inf", "-0.1", "null", "1e3000", "9"*400):
            row = values.copy()
            row[12] = bad
            with self.subTest(cpu=bad), self.assertRaises(RuntimeError):
                self.read_stats(header + " ".join(row) + "\n")
        with self.assertRaises(RuntimeError):
            self.read_stats(header + "16 " + " ".join(values[1:]) + "\n")
        with self.assertRaises(RuntimeError):
            self.read_stats(self.base + "\n15 1 NA 200 3\n")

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
        first = "GPU0:\n deviceName = A\n driverName = iris\n driverVersion = 2\n apiVersion = 1.3.0\n"
        second = "GPU1:\n deviceName = B\n driverName = llvmpipe\n driverVersion = 25.2.8\n apiVersion = 1.4.318\n"
        info = driver_info(first + second, "B")
        self.assertEqual(info["driver"], "llvmpipe 25.2.8")
        self.assertEqual(info["driver_version"], "25.2.8")
        self.assertEqual(info["vulkan_api_version"], "1.4.318")
        for kind in ("", "PHYSICAL_DEVICE_TYPE_CPU", "PHYSICAL_DEVICE_TYPE_VIRTUAL_GPU"):
            with self.assertRaises(RuntimeError):
                driver_info(first + f" deviceType = {kind}\n", "A", hardware=True)
        driver_info(first + " deviceType = PHYSICAL_DEVICE_TYPE_DISCRETE_GPU\n", "A", hardware=True)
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

    def test_peak_survives_lower_final_reading(self):
        result = dict(peak_rss_kib=None)
        update_memory(result, dict(rss_kib=282400, peak_rss_kib=282400))
        update_memory(result, dict(rss_kib=252948, peak_rss_kib=281712))
        self.assertEqual(result, dict(rss_kib=252948, peak_rss_kib=282400))

    def test_percentiles(self):
        rows = [dict(cpu_ms=1, latency_ms=i) for i in range(50, 0, -1)]
        with self.assertRaises(RuntimeError):
            summarize(rows[1:])
        result = summarize(rows)
        self.assertEqual((result["p50_ms"], result["p95_ms"], result["cpu_ms"]), (25, 48, 50))
        self.assertEqual(summarize([dict(row, cpu_wall_ms=10) for row in rows])["cpu_pct"], 10)

    def test_present_after_capture_and_old_draft(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            log, stats = out / "app.log", out / "stats"
            log.write_text("view 0 0 1 1 1000 120 o\n")
            data = self.base + "\n10 1 4 200 3\n"
            stats.write_text(data)
            self.assertTrue(startup_ready(out))
            log.write_text(log.read_text() + "view 0 0 1 1 1000 120 oo\n")
            self.assertIsNone(key_frame(out, 0, "oo", 10_500_000))
            stats.write_text(data + "11 1 4 200 3")
            self.assertIsNone(key_frame(out, 0, "oo", 10_500_000))
            stats.write_text(stats.read_text() + "\n")
            cursor, row = key_frame(out, 0, "oo", 10_500_000)
            self.assertEqual((cursor, row["t_ms"]), (2, 11))
            self.assertIsNone(key_frame(out, cursor, "oo", 11_100_000))
            with self.assertRaises(RuntimeError):
                key_frame(out, 0, "oo", 12_000_000)

    def test_recreated_swapchain_retries_same_slot(self):
        with tempfile.TemporaryDirectory() as tmp, patch("typing_lab.now", return_value=2_000_000_000):
            out = Path(tmp)
            log, stats = out / "app.log", out / "stats"
            prefix = "view 0 0 1 1 1000 120 "
            log.write_text(prefix + "1 o\n" + prefix + "1 o\n")
            data = self.base + " " + self.stages + "\n10 1 2 0 1 1 1 NA NA NA 0 0 NA 10000000\n"
            stats.write_text(data)
            self.assertTrue(startup_ready(out))
            log.write_text(log.read_text() + prefix + "2 o\n" + prefix + "2 oo\n")
            self.assertIsNone(key_frame(out, 1, "oo", 15_000_000))
            stats.write_text(data + "15 1 2 5000 1 1 1 NA NA NA 0 0 0 15000000\n")
            self.assertEqual(key_frame(out, 1, "oo", 15_000_000)[0], 2)
            self.assertIsNone(key_frame(out, 1, "o", 15_000_000))
            with self.assertRaises(RuntimeError):
                key_frame(out, 1, "oo", 15_000_001)
            with patch("typing_lab.now", return_value=14_999_999), self.assertRaises(RuntimeError):
                key_frame(out, 1, "oo", 15_000_000)
            for suffix in ("0 o", "1 o", "4 o", "o"):
                with self.subTest(suffix=suffix), self.assertRaises(RuntimeError):
                    view_attempts(log.read_text() + prefix + suffix)

    def test_fractional_capture(self):
        def fake(*args):
            self.assertEqual(args[args.index("-g")+1], "230,915 425x25")
            buf = io.BytesIO()
            Image.new("RGB", (680, 40)).save(buf, "PPM")
            return buf.getvalue()
        _, crop = capture(fake, 192, (232, 918, 420, 18))
        self.assertEqual(crop.size, (672, 29))

    def test_focus(self):
        node = dict(pid=3, focused=True, visible=True)
        self.assertIs(focused(dict(nodes=[node]), 3), node)
        self.assertIsNone(focused(node, 4))
        self.assertIsNone(focused(dict(node, focused=False), 3))


if __name__ == "__main__":
    unittest.main()
