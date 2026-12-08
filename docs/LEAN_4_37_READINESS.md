# Lean 4.37 readiness (lean-ui)

Branch `chore/lean-4.37-rc2` pins `lean/lean-toolchain` to `leanprover/lean4:v4.37.0-rc2`; no
source change was needed. Stack-wide notes: `Th0rgal/turbo-lean` `docs/LEAN_4_37_READINESS.md`.

Canary (2026-12-08, `LEAN_NUM_THREADS=2`): `LeanUI`, `LeanUISpec`, `LeanUIRuntime` (all 4 C11 leaf
shims against rc2 `lean.h`) build with `warningAsError` and 0 warnings; `lean-ui-selftest`
(relinked with system `cc` from the `.rsp`, as CI does) reports `ok` on lavapipe, including the
CPU vs GPU readback cases.

GA day:
1. Set `TURBO_LEAN_COMMIT` in `.github/workflows/ci.yml` to a turbo-lean commit that includes
   turbo-lean#696 (`.olean` v4 support); older turbo-lean cannot build any 4.37 project.
2. Replace `v4.37.0-rc2` with `v4.37.0` in `lean/lean-toolchain`, run CI, merge.
