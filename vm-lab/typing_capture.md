# Persistent composer observation

Build the Orb window as in [typing-orb](../docs/benchmarks/typing-orb.md).
Use the same Wayland headers and scanner. With WINDOW set to the executable
and LAB to a fresh external directory, run from the repo root.

```sh
curl -fsSL https://raw.githubusercontent.com/swaywm/wlr-protocols/b010a03648b88d143236de193bddbfea0c08bc84/unstable/wlr-screencopy-unstable-v1.xml -o "$LAB/copy.xml"
vm-lab/build-typing-capture "$WINDOW" "$LAB/copy.xml"
python3 -B vm-lab/test_typing_capture.py
python3 -B vm-lab/test_typing_capture.py "$WINDOW" "$LAB"
```

Run `vm-lab/lean-ui-typing-bench --window "$WINDOW" --observer screencopy --out "$LAB/runs"`.
The helper stays open around the seed and key loop. Initial and final full
screenshots use grim. The live test exercises this same path with glyph,
focus, draft and telemetry checks.

One request per call, no cursor, single upright output. Protocol v1 offers
SHM before copy. The helper reuses one buffer, blocks in Wayland dispatch
and timestamps the ready callback with CLOCK_MONOTONIC before conversion
and IPC. Errors abort the run. The wrapper bounds each read to
three seconds. Both edges expand to multiples of five before device cropping.

Local check on Sway 1.9 pixman, i7-7700, Mesa 25.2.8 lavapipe, Orb 01e425e,
LeanUI 41a11eb. Both scales passed 3 warmups and 50 measured keys. Seed and
final pixels matched full grim crops. In comparison.json the stationary
probe times 60 calls per method, grim first. CPU per call includes Python
and reaped child processes, including startup, excluding Sway and Orb.

| Scale | CPU ms grim / helper | Median wall ms grim / helper |
|---|---|---|
| 1 | 2.20 / 0.83 | 15.97 / 16.03 |
| 1.6 | 2.30 / 0.26 | 16.00 / 16.00 |

One sample per scale. The legacy crop drops two logical pixels on the right.
The helper ends timing earlier than grim's PPM receipt. Frame cadence still
limits observations. These figures cannot establish a typing latency gain.
