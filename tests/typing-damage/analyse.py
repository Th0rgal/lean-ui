"""Validate two interleaved pairs of native typing runs and compare their pixels."""
import gzip
import json
import math
import statistics
from collections import defaultdict
from pathlib import Path

from PIL import Image, ImageChops


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def percentile(values, fraction):
    return sorted(values)[math.ceil(len(values) * fraction) - 1]


def verify_pixels(first, second):
    expected = {"initial.png", "final.png", "seed.png"} | {f"key-{i}.png" for i in range(1, 54)}
    for folder in (first, second):
        require({f.name for f in folder.glob("*.png")} == expected, f"incomplete crops in {folder}")
    for name in sorted(expected):
        with Image.open(first / name) as a, Image.open(second / name) as b:
            require(a.size == b.size, f"size mismatch in {second / name}")
            difference = ImageChops.difference(a.convert("RGB"), b.convert("RGB"))
            require(difference.getbbox() is None, f"pixel mismatch in {second / name}")


def load_run(folder, summary):
    keys = [json.loads(line) for line in (folder / "keys.jsonl").read_text().splitlines()]
    require(len(keys) == 53 and summary["work_units"] == 50 and
            summary["error_count"] == 0 and summary["turns"] == 1000, f"invalid run in {folder}")
    previous = 0
    for i, key in enumerate(keys, 1):
        start, end = key["injected_ns"], key["observed_ns"]
        require(key["index"] == i and key["warmup"] == (i <= 3) and key["telemetry"]
                and previous < start < end and key["latency_ms"] == (end-start)/1e6,
                f"inconsistent key {i} in {folder}")
        previous = end
    for q, field in ((.5, "p50_ms"), (.95, "p95_ms")):
        require(percentile([k["latency_ms"] for k in keys[3:]], q) == summary[field],
                f"incorrect {field} in {folder}")
    return dict(summary=summary, keys=keys, stats=(folder / "stats").read_text(),
                outputs=json.loads((folder / "outputs.json").read_text()))


def main():
    samples = defaultdict(list)
    records = []
    environments = set()
    for label in ("main-1", "candidate-2", "candidate-3", "main-4"):
        root = Path("test-" + label)
        rows = [json.loads(line) for line in (root / "runs.jsonl").read_text().splitlines()]
        require(len(rows) == 2 and {r["scale120"] for r in rows} == {120, 192}, f"bad scales in {root}")
        for row in rows:
            scale = row["scale120"]
            environments.add((row["gpu"], row["device"], row.get("driver"), row.get("observer", "grim")))
            record = load_run(root / f"{scale}-1", row)
            records.append(dict(build=label, **record))
            samples[scale, label.split("-")[0]].extend(record["keys"][3:])
    require(len(environments) == 1, "observer or GPU differs between runs")
    for scale in (120, 192):
        for first, second in (("main-1", "candidate-2"), ("main-4", "candidate-3")):
            verify_pixels(*(Path("test-" + label, f"{scale}-1") for label in (first, second)))
    dst = Path("delivery/evidence")
    dst.mkdir(parents=True, exist_ok=True)
    with gzip.open(dst / "typing.jsonl.gz", "wt") as stream:
        for record in records:
            print(json.dumps(record), file=stream)
    for scale in (120, 192):
        medians = []
        for name in ("main", "candidate"):
            data = samples[scale, name]
            latencies = [key["latency_ms"] for key in data]
            render = [key["telemetry"][-1]["render_us"]/1000 for key in data]
            medians.append(percentile(latencies, .5))
            print(scale, name, "p50", medians[-1], "p95", percentile(latencies, .95),
                  "last_render_ms", percentile(render, .5),
                  "cpu_ms_per_key", statistics.mean(key["cpu_ms"] for key in data))
        print("benefit_pct", scale, 100*(1-medians[1]/medians[0]))
    print("work_units=400 error_count=0")


if __name__ == "__main__":
    main()
