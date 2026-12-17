#!/usr/bin/env python3
"""
Wave ∞ Stateful Adversarial Monkey & Metamorphic WISIWIS Fuzzer (`vm-lab/monkey_fuzzer.py`).

Builds and runs:
1. `MonkeyOracle.lean`: 50,000+ seeded stateful steps across `FenwickHeightTree` (checked against
   an O(N) model), `HybridInputSession` (5 fractional DPI scales, cross-divider grabs, focus loss),
   HarfBuzz-shaped `ComposerBuffer` (accents, combining marks, ZWJ emoji, ligatures, 100 KB paste),
   and `Runtime.stepEvent` (focus-loss press reset, scale hot-switch drag reset, native IME rect).
2. Automatic `ddmin`-style step count bisection when any seed fails so the minimal failing prefix
   length is reported deterministically.
"""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import time

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE.parent / "lean"
BUILD = LEAN_DIR / ".lake/build"


def build_monkey_binary(out_dir: Path) -> Path:
    out = out_dir.resolve()
    if out.is_relative_to(HERE.parent):
        raise ValueError("--out must be outside the repository")
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(BUILD / "lib/lean"))

    def run(*cmd):
        subprocess.run([str(c) for c in cmd], cwd=LEAN_DIR, env=env, check=True)

    prefix = Path(
        subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN_DIR, env=env)
        .decode()
        .strip()
    )
    c_file = out / "MonkeyOracle.c"
    o_file = out / "MonkeyOracle.o"
    run("lean", "-j", "1", "-M", "6144", "--root", HERE.parent, "-c", c_file, HERE / "MonkeyOracle.lean")
    run("cc", "-O2", "-DLEAN_EXPORTING", "-I", prefix / "include", "-c", c_file, "-o", o_file)

    def response(name: str):
        return shlex.split((BUILD / "bin" / f"{name}.rsp").read_text())

    demo = response("orb-desktop-demo")
    goldens = response("leanui-kit-goldens")
    objects = dict.fromkeys(
        entry
        for entry in demo + goldens
        if entry.endswith(".c.o.export")
        and "/LeanUIDemo/" not in entry
        and not entry.endswith("/GoldenDemo.c.o.export")
    )
    for module in ("WebView/Session", "Widgets/FenwickHeightIndex"):
        if not any(entry.endswith(f"/LeanUI/{module}.c.o.export") for entry in objects):
            source = BUILD / "ir/LeanUI" / f"{module}.c"
            leaf = out / f"{source.stem}.o"
            run("cc", "-O2", "-DLEAN_EXPORTING", "-I", prefix / "include", "-c", source, "-o", leaf)
            objects[str(leaf)] = None
    archive_index = next(i for i, e in enumerate(goldens) if e.endswith("/liblean_ui_c.a"))
    tail = iter(goldens[archive_index:])
    system_args = []
    for arg in tail:
        if arg == "--sysroot":
            next(tail)
        elif arg == "-L":
            lib = next(tail)
            if not lib.endswith("/lib/glibc"):
                system_args.extend((arg, lib))
        elif arg not in {"-lc_nonshared", "-l:ld.so", "-lpthread_nonshared", "-fuse-ld=lld"}:
            system_args.append(arg)

    bin_path = out / "monkey-oracle"
    run(
        "cc",
        "-o",
        bin_path,
        o_file,
        *objects,
        *system_args,
        "-L",
        prefix / "lib",
        f"-Wl,-rpath,{prefix / 'lib/lean'}",
    )
    return bin_path


def shrink_failing_steps(bin_path: Path, seed: int, hi: int) -> int:
    lo = 1
    best = hi
    while lo <= hi:
        mid = (lo + hi) // 2
        proc = subprocess.run(
            [str(bin_path), "--seed", str(seed), "--steps", str(mid)],
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            best = mid
            hi = mid - 1
        else:
            lo = mid + 1
    return best


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--steps", type=int, default=50000)
    parser.add_argument("--seeds", type=int, nargs="+", default=[20261214, 1602560, 31415926])
    args = parser.parse_args()

    t0 = time.monotonic()
    bin_path = build_monkey_binary(args.out)
    results = []
    total_steps = 0
    for seed in args.seeds:
        proc = subprocess.run(
            [str(bin_path), "--seed", str(seed), "--steps", str(args.steps)],
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            min_steps = shrink_failing_steps(bin_path, seed, args.steps)
            summary = {
                "status": "FAIL",
                "seed": seed,
                "minimal_failing_steps": min_steps,
                "stderr": proc.stderr.strip(),
                "stdout": proc.stdout.strip(),
            }
            (args.out / "monkey-results.json").write_text(json.dumps(summary, indent=2) + "\n")
            raise SystemExit(json.dumps(summary, indent=2))
        results.append({"seed": seed, "steps": args.steps, "output": proc.stdout.strip()})
        total_steps += args.steps

    summary = {
        "status": "PASS",
        "total_steps": total_steps,
        "seeds": args.seeds,
        "elapsed_sec": round(time.monotonic() - t0, 3),
        "runs": results,
    }
    (args.out / "monkey-results.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
