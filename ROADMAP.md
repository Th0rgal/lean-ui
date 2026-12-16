# `lean-ui` Roadmap & Non-Overlapping Contribution Targets

_Layer 1: GPU-accelerated native UI engine written in Lean 4 (plus small C shims for the system libraries)_

> Architectural & milestone specifications: [`docs/ROADMAP_V2.md`](docs/ROADMAP_V2.md).

This file maps **what is already on `main`** and **self-contained targets that are safe to grab right now** via the fast-tracked `tier:mechanical-only` PR lane (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 1. Completed tracks

Nothing is in flight on these files. `.github/workflows/triage.yml` no longer tags an active-overlap glob for them.

| Track | Status | Evidence on `main` |
| :--- | :--- | :--- |
| `lean-ui` v2 engine & shared widget kit | **DONE** | Wave 1–2 merged in [#6](https://github.com/Th0rgal/lean-ui/pull/6) (`d4c2cdf`). Spec lock, Wave 3 lavapipe parity (`36/36`; `min SSIM = 0.999895` when recorded, `0.999982` on the current tree) and the hybrid `lean-native` receipt are recorded in [`docs/ROADMAP_V2.md`](docs/ROADMAP_V2.md). `LeanUI.Kit` and the Dec 2026 engine are on `main` at `9d45fee`. |

---

## 2. Open & Safe-to-Grab Contribution Targets (`tier:mechanical-only`)

These targets sit outside `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml), so clean PRs get instant mechanical verification and fast-track review/merge:

| Target | Scope (Outside Protected Paths) | Local Verification | Win Metric |
| :--- | :--- | :--- | :--- |
| **Proof golf on layout, damage, focus & glyph-atlas lemmas** | `lean/LeanUI/**` *(outside `Kernel.lean`, `V2Defs.lean`, `Widgets/**`, `Spec/**`)* | `turbo-lean --project-dir lean pr-verify` | Lower check time & cleaner proof structure (`0 sorryAx`) |
| **Deterministic headless offscreen & keyboard focus tests** | `lean/LeanUI/**`, `tests/**` | `turbo-lean --project-dir lean pr-verify` | Expanded keyboard navigation & high-DPI clipping coverage |
| **Zero-allocation palette & typography helpers** | `lean/LeanUI/**` *(outside C shims & `Spec/**`)* | `turbo-lean --project-dir lean pr-verify` | Zero per-frame allocations on light/dark theme switches |

### Claim Hygiene (No Permanent Locks)

- Comment on an existing issue (or open a short issue) linking your branch when starting a target.
- **Claims expire automatically after 7 days** without an open draft or ready PR so tasks never stay permanently locked.
