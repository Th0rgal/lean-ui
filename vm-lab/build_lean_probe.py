#!/usr/bin/env python3
import argparse
import os
from pathlib import Path
import shlex
import subprocess


HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE.parent / "lean"
BUILD = LEAN_DIR / ".lake/build"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    if out.is_relative_to(HERE.parent):
        parser.error("--out must be outside the repository")
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(BUILD / "lib/lean"))

    def run(*command):
        subprocess.run(command, cwd=LEAN_DIR, env=env, check=True)

    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN_DIR, env=env).decode().strip())
    root = out / "ReproLean.c"
    obj = out / "ReproLean.o"
    run("lean", "-j", "1", "-M", "6144", "--root", HERE.parent, "-c", root, HERE / "ReproLean.lean")
    run("cc", "-O2", "-DLEAN_EXPORTING", "-I", prefix / "include", "-c", root, "-o", obj)

    def response(name):
        return shlex.split((BUILD / "bin" / f"{name}.rsp").read_text())

    demo = response("orb-desktop-demo")
    goldens = response("leanui-kit-goldens")
    objects = dict.fromkeys(entry for entry in demo + goldens if entry.endswith(".c.o.export")
                            and "/LeanUIDemo/" not in entry and not entry.endswith("/GoldenDemo.c.o.export"))
    for module in ("WebView/Session", "Widgets/FenwickHeightIndex"):
        if not any(entry.endswith(f"/LeanUI/{module}.c.o.export") for entry in objects):
            source = BUILD / "ir/LeanUI" / f"{module}.c"
            leaf = out / f"{source.stem}.o"
            run("cc", "-O2", "-DLEAN_EXPORTING", "-I", prefix / "include", "-c", source, "-o", leaf)
            objects[str(leaf)] = None
    archive_index = next(index for index, entry in enumerate(goldens) if entry.endswith("/liblean_ui_c.a"))
    goldens = iter(goldens[archive_index:])
    system_args = []
    for argument in goldens:
        if argument == "--sysroot":
            next(goldens)
        elif argument == "-L":
            library = next(goldens)
            if not library.endswith("/lib/glibc"):
                system_args.extend((argument, library))
        elif argument not in {"-lc_nonshared", "-l:ld.so", "-lpthread_nonshared", "-fuse-ld=lld"}:
            system_args.append(argument)
    run("cc", "-o", out / "repro-lean", obj, *objects, *system_args, "-L", prefix / "lib",
        f"-Wl,-rpath,{prefix / 'lib/lean'}")


if __name__ == "__main__":
    main()
