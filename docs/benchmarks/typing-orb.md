# Typing in a 1,000-turn Orb conversation

The lab opens the native Orb desktop on a private headless Sway output. It uses
Orb's own long-transcript generator, `DesktopState.liveTurns`, `desktopReducer`
and `renderDesktopView`, with turn 1,000 visible. A benchmark entry point
replaces the production launcher. There is no Core service, network traffic
from live producers, streaming, or WPE transcript. This measures the native
desktop with a synthetic conversation. It does not reproduce the backend or
workload of the December 17 comparison.

## Reproduce

Use the repository's [Ubuntu setup](../../AGENTS.md), Sway, grim, Pillow,
wayland-scanner, vulkan-tools, Mesa Vulkan drivers and DejaVu Sans. Use an unprivileged user.
The external build directory keeps Orb's pinned LeanUI dependency out of the
build. The generated Lake package links this checkout and compiles the new
entry point in the same module as Orb's private transcript generator.

```bash
lab=$(mktemp -d)
git clone https://github.com/Th0rgal/orb.git "$lab/orb"
git -C "$lab/orb" checkout 01e425e9893fdd230d2bc83d6b951950d0e5ef72
curl -fsSL https://raw.githubusercontent.com/swaywm/wlroots/0855cdacb2eeeff35849e2e9c4db0aa996d78d10/protocol/virtual-keyboard-unstable-v1.xml -o "$lab/k.xml"
echo "7ad7870003ecd592cae47dc19d277a609b7f18fd7b7be012623cf3225a7294f5  $lab/k.xml" | sha256sum -c
vm-lab/build-typing "$lab/orb" "$lab/build" "$lab/k.xml"
python3 -B vm-lab/test_typing_lab.py
vm-lab/lean-ui-typing-bench --window "$lab/build/.lake/build/bin/lean-ui-typing-window" \
  --out "$lab/data" --warmup 3 --repetitions 2 --gpu lavapipe
```

Each repetition starts a fresh Sway, keyboard and window per scale. Select
one with `--scale120 120` or `--scale120 192`. Use a new output directory
outside the checkout. For hardware use `--gpu hardware` with a DRM render
node accessible to wlroots GLES2 and a hardware Vulkan ICD. The lab checks
the actual output mode, scale, focused PID and Vulkan instancing. Software
mode pins Mesa's lvp ICD. Hardware mode rejects CPU Vulkan devices. A missing
device, failed key or missing telemetry invalidates the run and exits nonzero.
Check the exit status and expected number of rows before using a batch.

For a persistent Wayland connection, build the [screencopy helper](../../vm-lab/typing_capture.md)
and select `--observer screencopy`. This records the ready callback time before
conversion. The default `--observer grim` records receipt of the crop. Keep
the observer fixed within each comparison. Both methods include compositor
cadence and neither measures physical display latency.

## Measurement

A persistent virtual keyboard timestamps each US O press immediately before
sending press and release via Wayland. The endpoint is receipt of the first
grim PPM crop that contains the full expected draft. Both clocks are Linux
CLOCK_MONOTONIC. This includes compositor sampling and readback overhead.
It is an upper bound on the time until a compositor screenshot shows the glyph.
It excludes physical keyboard and monitor latency.

The initial draft has one calibration `o`. After each key the detector checks
the exact count of separate rings in Orb's composer viewport, their dark
centres, strokes, spacing, baseline and similarity to the calibration glyph.
A narrow trailing caret is optional. The rendered draft must independently
match the expected text. A different font, wrapped text or unexpected layout
can reject a run. Keep the 1–10 warmup keys and 50 measured keys on one line.

- `runs.jsonl` contains nearest-rank p50 and p95 in ms per repetition.
  CPU sums Linux process user and system ticks around each measured key,
  including lavapipe worker threads and excluding Sway and the observer.
  Percent is relative to one core, divided by the summed wall intervals
  bracketing the tick reads (`cpu_wall_ms`). Tick resolution here was 10 ms.
  The earlier archives used summed visual latency as an approximate denominator.
- Each subdirectory contains `keys.jsonl`, screenshots, per-key crops,
  output metadata, logs, config and the original `stats` file.

## Run evidence

Each `runs.jsonl` row records completed measured keys (`work_units`) and
`error_count`. A failure retains the partial count, sets one error and leaves
unavailable metadata null. Only accept 50 work units and zero errors.

- `turns` comes from Orb's `liveTurns.length` after rendering. Every frame
  must show the expected mission with 1,000 loaded turns, no pending history,
  load error, older page or continuation cursor. This counts loaded turns,
  including those outside the viewport. The offline native fixture bypasses
  the web cache and staged history transfer in [Orb #2913](https://github.com/Th0rgal/orb/pull/2913).
  It cannot test that web recovery path.
- `effective_scale` is Sway's floating-point scale. `app_scale120` is the
  Wayland client's scale in 120ths. Both must match the requested mode.
- `renderer` records the verified `vkInstanced` backend. `device` comes from
  that Vulkan session. The lab matches the device name to `vulkaninfo --summary`
  under the same ICD environment and records `driver`, `driver_version`,
  `driver_info` and `vulkan_api_version`. Missing or conflicting driver
  identities fail the run. `compositor` includes the Sway version.
- Each key records the window process's Linux `VmRSS` and `VmHWM` in KiB
  as `rss_kib` and `peak_rss_kib`. The run summary reports the final RSS
  and the maximum of both counters across startup, every warmup and measured
  key, and the final check. This retains a brief peak even when the last
  high-water reading is lower. Sway and observer processes are excluded.

## Frame telemetry

The window receives `LEANUI_STATS` as an absolute file path. Write this
whitespace-separated header and flush one newline-terminated row per present.

```text
t_ms poll_us render_us since_prev_us damage_px pump_us view_us shape_us layout_us scene_us vk_record_us vk_present_us cpu_pct t_ns
```

The [stats writer](https://github.com/lfglabs-dev/lean-ui/blob/70ed5982657bbf5145d031d417a8fbb7e00df08e/lean/LeanUI/FrameStats.lean)
emits `NA` for `shape_us`, `layout_us` and `scene_us` in Orb's custom view
because it does not forward the Kit probe. The first frame and intervals
without CPU samples also have `cpu_pct=NA`. The reader preserves these as
JSON `null` and keeps measured zeros. CPU may be a nonnegative integer or
decimal percentage, including values above 100. All other fields require
nonnegative integers when present. The reader accepts `NA` for both Vulkan
timings in CPU logs. The live lab requires both timings on every matched
extended row because the window must use Vulkan instancing.

The reader checks that `t_ms` equals `t_ns` truncated to milliseconds. Only
`t_ns` (CLOCK_MONOTONIC at the end of present) is used to check extended
row times. Before warmup the observer waits for one second without presents.
Each view attempt records the number of successful frames plus one.
Swapchain retries replace the previous attempt at the same ordinal. Only
the final attempt pairs with the flushed presentation. The observer selects
the first new frame with the expected draft. A missing presentation times
out. The cursor advances after each key. Archived logs without ordinals
require exactly one view per presentation.
The writer can finish after the screenshot. Waiting for its row does not
change the visual timestamp. Earlier archives used interval matching, so
their first warmup can include an in-flight startup frame.

The baseline writer emits only the first five columns. For these rows the
observer accounts for millisecond truncation in `t_ms` and emits JSON `null`
for all nine absent fields, including `cpu_pct` and `t_ns`. The process CPU
summary still comes from Linux ticks. The archive retains the original
whitespace stats and normalizes each key's telemetry to the full field set.

### Writer compatibility

[Raw compatibility runs](typing-orb-writers.jsonl.gz) cover each scale once
with the five-column writer at `41a11eb` and once with the 14-column writer
from [PR #48](https://github.com/lfglabs-dev/lean-ui/pull/48) at `70ed598`.
Each object includes the untouched stats text and the per-key records. The
extended writer produced integer CPU percentages and unavailable samples.
Unit tests also cover fractional percentages. Use these runs to check
parsing and association only.

To repeat the extended check, create a detached worktree at the writer
commit and copy the lab's `build-typing`, `Typing.lean` and `typing_keyboard.c`
into its `vm-lab/`. Run that copy of `build-typing` with a fresh build directory,
then pass its window binary to this branch's observer with `--repetitions 1`.

## Local software baseline, 2026-12-19

LeanUI `41a11eb8546a02a1927a494a317f23b23d3c9e6a`, Orb as pinned above,
Lean 4.36.0, Intel Core i7-7700, Ubuntu 24.04, Sway 1.9 with pixman,
Mesa 25.2.8 lavapipe (llvmpipe LLVM 20.1.2, 256 bits). Shared host with
no CPU pinning. Hardware was unavailable.

[Per-run evidence and raw keys](typing-orb-metadata.jsonl.gz) includes the
native view logs, Sway output metadata and frame stats. All four fresh runs
reported 1,000 turns, 50 measured keys, zero errors and driver llvmpipe 25.2.8.
The table rounds the effective scale to one decimal place.

| Output | Rep | p50 ms | p95 ms | App CPU % | RSS KiB | Peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| 1920×1200 @1 | 1 | 325.3 | 385.6 | 192 | 231064 | 263596 |
| 2560×1600 @1.6 | 1 | 415.4 | 454.8 | 301 | 263456 | 281844 |
| 1920×1200 @1 | 2 | 300.9 | 374.3 | 202 | 231292 | 263996 |
| 2560×1600 @1.6 | 2 | 436.0 | 543.8 | 284 | 263776 | 281116 |

### Earlier measurements

These batches predate per-run RSS and driver capture. The second repeated
the measurement after tightening harness validation. All eight runs returned
50 work units and zero errors.

| Batch | Output | Rep | p50 ms | p95 ms | App CPU % |
|---|---|---:|---:|---:|---:|
| baseline | 1920×1200 @1 | 1 | 331.9 | 410.8 | 187 |
| baseline | 2560×1600 @1.6 | 1 | 450.9 | 682.8 | 264 |
| baseline | 1920×1200 @1 | 2 | 444.8 | 638.7 | 153 |
| baseline | 2560×1600 @1.6 | 2 | 538.0 | 780.1 | 234 |
| baseline-final | 1920×1200 @1 | 1 | 332.4 | 390.4 | 189 |
| baseline-final | 2560×1600 @1.6 | 1 | 474.2 | 625.0 | 261 |
| baseline-final | 1920×1200 @1 | 2 | 351.3 | 403.1 | 186 |
| baseline-final | 2560×1600 @1.6 | 2 | 532.3 | 735.3 | 242 |

[Raw JSONL](typing-orb.jsonl.gz) contains one object per run with the
summary, all 53 key records, original stats text and Sway output metadata.
In the final batch the median last-frame `render_us` per measured key was
316–334 ms at 1× and 450–506 ms at 1.6×. Rendering accounts for much of the
observed interval. The telemetry does not isolate a particular rendering stage.
