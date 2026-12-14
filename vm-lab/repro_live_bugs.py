#!/usr/bin/env python3
import argparse
import json
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
BASELINE = "6ebce915ce2d0e9c0e690cfbc580cc0af3b3faf4"
CASES = {
    "lean": {"L5-word-2", "L5-accent-ligature", "L8-mask-stage", "L8-mask-sidebar", "L8-sidebar-width"},
    "webview": {"L1-bubble", "L1-remainder-motion", "L1-remainder-idle", "L7-selection", "L7-release-position"},
}
SUPPLEMENTAL = {"lean": {"fenwick-variable-height"}, "webview": set()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--webview-bin", type=Path, required=True)
    parser.add_argument("--wpe-wrapper", type=Path)
    parser.add_argument("--expect-red", action="store_true", help="require every probe to fail on the pinned baseline")
    args = parser.parse_args()
    out = args.out.resolve()
    if out.is_relative_to(HERE.parent):
        parser.error("--out must be outside the repository")
    out.mkdir(parents=True, exist_ok=True)
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE, text=True).strip()
    if args.expect_red and head != BASELINE:
        parser.error(f"--expect-red requires {BASELINE}; found {head}")
    webview = [args.webview_bin.resolve()]
    if args.wpe_wrapper:
        webview.insert(0, args.wpe_wrapper.resolve())
    result = {"head": head, "expect_red": args.expect_red, "groups": {}}
    infrastructure = False
    for group, command in (("lean", [args.lean_bin.resolve()]), ("webview", webview)):
        try:
            run = subprocess.run(command, cwd=out, text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, timeout=45)
            output, status = run.stdout, run.returncode
        except subprocess.TimeoutExpired as error:
            output = (error.stdout or b"").decode(errors="replace") + "\ninfrastructure: timeout\n"
            status = 2
        except OSError as error:
            output, status = f"infrastructure: {error}\n", 2
        (out / f"{group}.log").write_text(output)
        print(output, end="")
        matches = re.findall(r"^(RED|PASS) (\S+) observed=(.*?) expected=(.*)$", output, re.MULTILINE)
        cases = {name: {"status": state, "observed": observed, "expected": expected}
                 for state, name, observed, expected in matches}
        expected = CASES[group] if args.expect_red else CASES[group] | SUPPLEMENTAL[group]
        expected_status = int(any(case["status"] == "RED" for case in cases.values()))
        infrastructure |= (len(matches) != len(expected) or cases.keys() != expected
                           or status != expected_status)
        result["groups"][group] = {"argv": [str(arg) for arg in command], "exit": status, "cases": cases}
    desired = "RED" if args.expect_red else "PASS"
    legacy = {name: case for group, data in result["groups"].items()
              for name, case in data["cases"].items() if name in CASES[group]}
    passed = sum(case["status"] == desired for case in legacy.values())
    total = sum(map(len, CASES.values()))
    result["legacy"] = {"matched": passed, "total": total, "expected": desired}
    result["exit"] = 2 if infrastructure else int(any(
        case["status"] != desired for group in result["groups"].values() for case in group["cases"].values()))
    (out / "repro-results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{passed}/{total} {desired}" if not infrastructure else "infrastructure: incomplete probe evidence")
    return result["exit"]


if __name__ == "__main__":
    raise SystemExit(main())
