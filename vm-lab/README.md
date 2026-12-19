# Wave 0–2 VM Lab

Wave 0 baseline: `6ebce915ce2d0e9c0e690cfbc580cc0af3b3faf4`. Build the Lean
libraries and native demo/kit targets first; the probe uses their generated C and
Lake response files. The compositor probe needs Sway, `grim`, Pillow,
`wayland-scanner`, and `wlr-virtual-pointer-unstable-v1.xml`. The native text
probe uses IBM Plex Sans and Lilex. On the prepared VM:

```bash
source /var/lib/orb-node/work/wave0/env.sh
cd /var/lib/orb-node/work/repos/lean-ui
bash "$WAVE0/build-wpe.sh"
out="$WAVE0/wave12-lab"
vm-lab/build_lean_probe.py --out "$out"
cc -std=gnu11 -O2 -Wall -Wextra -Werror -Ic vm-lab/repro_webview.c \
  c/lean_ui_webview_ipc.c c/lean_ui_webview_spawn.c -o "$out/repro-webview"
vm-lab/run_tier1_wayland.py --out "$out/sway" \
  --protocol "$WAVE0/protocol/wlr-virtual-pointer-unstable-v1.xml" --app "$out/repro-lean" \
  --webview-bin "$out/repro-webview" --wpe-wrapper "$WAVE0/run-wpe.sh"
```

All outputs must stay outside the checkout. The paths in the example are VM
defaults, not harness requirements. The prepared WPE wrapper disables WebKit's
inner sandbox only inside a network-isolated Bubblewrap namespace, for trusted
local test pages. The protocol XML in the VM was fetched from
`swaywm/wlr-protocols` at `b010a03648b88d143236de193bddbfea0c08bc84`.

Sway runs at `2560x1600 @ 1.6x` with `us(intl)` and `scroll_factor=0.5`.
The live LeanUI window receives virtual pointer movement and a finger axis;
`grim` must see the exact pixel change for `0.75 → 0.375 px`. The layout is
configured but the fixture does not inject keys. The ten regression probes
then run in the same compositor session, using native Lean widget layout and
headless WPE IPC rather than faking clicks on the probe window.

- L1 checks the editor's bubbling handler with a single non-coasting wheel
  event; separate finger streams test remainder retention across jitter and idle.
- L7 selects exactly `i` across two calibrated insertion stops with a `(3,2)`
  device-pixel drag and checks real release coordinates against a larger control.
- L5 checks shaped caret geometry and `clickAt`/`dragTo` around word boundaries,
  UTF-8 text, and Lilex's `->` shaping. L8 checks real menu padding masking and
  a common `354`-device-pixel sidebar/stage/input edge at `221 px @ 1.6x`.
- The supplemental Fenwick check covers exact variable-height offsets, collapsed
  rows, boundary clamping, and offsets after changing and appending heights.

Normal repro mode exits 0 only when all checks pass, 1 for regressions, and 2
for incomplete evidence. `repro_live_bugs.py --expect-red` is reserved for
the original Wave 0 binaries on the pinned base.

For the live Orb typing benchmark, see [Typing lab](../docs/benchmarks/typing-orb.md).
