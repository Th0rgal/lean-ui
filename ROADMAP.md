<!-- active-globs: lean/LeanUI/V2Defs.lean, lean/LeanUI/Widgets/**, docs/ROADMAP_V2.md -->
# `lean-ui` Roadmap & Non-Overlapping Contribution Targets

_Layer 1 — Pure Lean 4 GPU-Accelerated Native UI Engine_

> Architectural & milestone specifications: [`docs/ROADMAP_V2.md`](docs/ROADMAP_V2.md).

This file maps **what is actively in flight** (so contributors do not collide with ongoing waves) and **self-contained targets that are safe to grab right now** via the fast-tracked `tier:mechanical-only` PR lane (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 1. Active Tracks (In-Flight — Avoid Overlapping Here)

PRs touching the active path globs below are automatically tagged `warn:active-overlap` by `.github/workflows/triage.yml`.

| Active Track | Active Path Globs | Current Scope |
| :--- | :--- | :--- |
| `lean-ui` v2 Engine & Shared Widget Kit (`#6`) | `lean/LeanUI/V2Defs.lean`, `lean/LeanUI/Widgets/**`, `docs/ROADMAP_V2.md` | Flat-arena flex layout, damage culling, HarfBuzz LRU, and shared desktop widgets |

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
