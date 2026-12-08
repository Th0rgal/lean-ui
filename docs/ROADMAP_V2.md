# lean-ui v2 roadmap — spec lock

PR #5 (`feat/v2-step0-fast-ci`), base `main@948bd6f3fe452d9ff7d7b3c0cc83b365f370bdca`.
The v2 domain is `LeanUI.V2` in `lean/LeanUI/V2Defs.lean`. It imports only `LeanUI.Defs` and
`LeanUI.Kernel`, so it adds no shadow copies of `Rect`, `FlexItem`, `flexMain`, `roundRectOut`,
`Damage`, `FocusState`, or `CollisionFreeOn`. It imports no `Widgets.*` module, so Wave 1–2
runtime modules (`Layout`, `Scene`, `Text`, `Widgets.*`) can import `LeanUI.V2Defs` without a cycle.
Contracts live in `lean/LeanUI/Spec/{EngineV2Spec,WidgetKitSpec,MutantSuiteV2}.lean` and are
built as part of the `LeanUISpec` target.

## Baseline

v1, headless bench, 200 work units:

| work_units | error_count | cold_ms | rss_mib | p50_ms | p99_ms |
|---:|---:|---:|---:|---:|---:|
| 200 | 0 | 6.23 | 14.25 | 2.60 | 5.97 |

v2 must keep `error_count = 0` and must not regress `p99_ms`.

## Wave 1 — engine (`EngineV2Spec`)

- **Flat-arena flex.** Nodes live in one `Array ArenaFlexNode`. Children are the half-open span
  `[childBegin, childEnd)`. `arenaFlexMain` and `arenaFlexMainClamped` return exactly
  `LeanUI.flexMain` / `LeanUI.flexMainClamped` of that slice. A span past the arena returns `none`.
  The two measures really differ: `flexMainClamped` hands the space freed by a `maxMain` cap to
  the other items (`[5, 10]` vs `[5, 15]`, `arenaFlexMain_clamped_redistributes`).
- **Dirty-subtree damage.** `DamageTree` is a flat forest (`.leaf rect dirty rest`,
  `.node flag kids rest`). `cullSubtreeDamage` folds the outward device rects
  (`LeanUI.roundRectOut`) of dirty leaves with `LeanUI.Damage.add`. Every device pixel of an
  emitted rect is covered (`Damage.covers … = true`). An all-clean tree gives
  `needsRedraw = false`, so nothing is redrawn.
- **Bounded LRU.** `LruCache β` is keyed by a `UInt64` hash. `insert` keeps at most `cap` entries.
  Lookup is sound under a per-trace `CollisionFreeOn hash keys`, never global injectivity
  (false by pigeonhole for `Nat → UInt64`). Without it, a constant hash returns the wrong value.
- **Draw batches.** `coalesceBatches` merges adjacent prims that share a pipeline and a clip.
  Flattening the batches gives back the input sequence: `renderedPrims (coalesceBatches ps) = ps`.

## Wave 2 — widget kit (`WidgetKitSpec`)

- **VirtualList.** Prepending `delta` rows shifts `offsetY` and `scrollLimit` by `delta`, so the
  anchor row keeps its viewport `y`. Appending below an unpinned viewport leaves `offsetY`
  alone. A pinned list follows the new bottom. Both cases have zero layout jumps.
- **Overlays.** A focus request is granted only when `FocusState.admits` allows it, and focus stays
  inside the top modal trap. A refused request changes nothing. Focus chrome is a quiet `1px`
  `--focus-border` with zero outer halo.
- **Composer.** The proofs run against the real `LeanUI.Widgets.ComposerBuffer`. After a commit the
  caret is inside the text, preedit is recorded, and one undo restores the text, the clamped caret,
  and an empty preedit.
- **SidebarTree.** `visibleTreeRows` is a pre-order DFS flatten: the row itself comes first, and an
  expanded row shows every visible row of its children. `toggleExpand` is an involution and does
  not change other rows.
- **CodeBlock / DiffViewer.** `clampLineSlice` always stays inside the file. Sorted hunks are
  monotone in both the old and the new columns.
- **RichText.** The span cache is the Wave 1 LRU. It is bounded, and on a collision-free trace a
  hit returns the advance measured for that exact span.

## Wave 3 — parity and native backend (not in this lock)

- CPU vs lavapipe pixel parity at `SSIM >= 0.985` on the 36 goldens.
- `lean-native --backend=hybrid` on `lean/LeanUI/Kernel.lean`.
- Re-run the baseline bench and compare against the table above.

## Design tokens (`ui-style`)

App chrome uses the operational register. Long-form text (docs, notes) uses the editorial register.

| Token | Obsidian (dark) | Alabaster (light) |
|---|---|---|
| `bg` | `#141414` (`#1C1C1E` desktop) | `#F5F6F8` (`#F5F5F7` desktop) |
| `surface` | `#181818` (`#161618` desktop) | `#FFFFFF` |
| `surfaceHover` | `#1E1E1E` (`#2C2C2E` desktop) | `#ECEEF2` |
| `border` (`1px`) | `#262626` | `#DCE0E6` |
| `fgStrong` | `#F4F4F5` | `#111318` |
| `fgMuted` | `#8E8E93` | `#5A6070` |
| `fgSubtle` | `#636366` | `#8890A0` |

Editorial register: Warm Paper `#FBFAF6` (light) and Warm Charcoal `#131110` (dark). State
accents only: green `#199E70`/`#10855B`, blue `#86AEE4`/`#2D6FD1`, amber `#C98500`/`#B37400`,
red `#E05D5D`/`#CC3B3B`.

Fonts: `IBM Plex Sans` for UI chrome, `Michelangelus` for desktop prose, and `Lilex` for code and
telemetry (`calt`/`liga`, `tnum` for numbers). Icons use `Font Awesome 7 Free`. Focus is a quiet
`1px` `--focus-border` with no outer halo.

## Consumer matrix

| Consumer | Layer | Wave 1 engine | Wave 2 widgets |
|---|---|---|---|
| `OrbDesktop` (`lean/OrbDesktop`, in repo) | reference shell | arena flex, damage cull, batches | VirtualList, Overlays, Composer, SidebarTree |
| `Th0rgal/scribe` (`ScribeDesktop`) | 3 | damage cull, span cache | Composer (IME), RichText, CodeBlock |
| `Th0rgal/folio-photos` | 3 | arena flex, LRU (thumbnails), batches | VirtualList, Overlays |
| `Th0rgal/fuji-bridge` | 3 | damage cull | Overlays, SidebarTree |
| `turbo-lean` / CI (Layer 2) | 2 | builds and `audit-spec` on every shard | — |

The Layer 3 rows show which features each app plans to use. They are not checked in this repo.

## Shard ownership

Each file has exactly one owner. Shards share no proofs, only the definitions in `V2Defs`.

| Shard | Owner | Imports |
|---|---|---|
| `V2Defs.lean` | Wave 1 | `LeanUI.Defs`, `LeanUI.Kernel` |
| `Spec/EngineV2Spec.lean` | Wave 1 | `LeanUI.V2Defs` |
| `Spec/WidgetKitSpec.lean` | Wave 2 | `V2Defs`, `EngineV2Spec` (LRU lemmas), `Widgets.Composer` |
| `Spec/MutantSuiteV2.lean` | mutant shard | `V2Defs`, `Widgets.Composer` |
| v1 `Spec/{Layout,Damage,SceneDamage,Focus,Atlas,Swapchain}Spec`, `MutantSuite` | v1 | unchanged |

## Human Spec Cards

Pinned to `(Th0rgal/lean-ui, PR #5 head, covered files below)`. Evidence tier is `kernel-checked`
unless noted. Gate: `lake build LeanUI LeanUISpec` with 0 warnings, 0 `sorryAx`, and 0
`native_decide`. `turbo-lean audit-spec --require-nonempty` reports `ok` on all 10 shards.

### Spec Card: Wave 1 engine — `LeanUI.V2.Spec` (`V2Defs.lean`, `Spec/EngineV2Spec.lean`)
- **Intent & violation harm:** A flex row, a damage cull, a cache hit, and a draw batch each do what the caller sees. A bug here mis-sizes a row, misses a dirty pixel, returns another key's value, or drops or reorders a draw.
- **Requirement mapping:**
  - `R1 arena slice = list slice, index-exact` -> `arenaSlice_eq_list`, `arenaSlice_getElem`, `arenaSlice_length` (`EngineV2Spec.lean:22,33,26`)
  - `R2 arena flex = kernel flex on the slice` -> `arenaFlexMain_equiv`, `arenaFlexMainClamped_equiv`, `arenaFlexMain_length`, `arenaFlexMain_rejects` (`:43,51,65,78`)
  - `R3 clamped differs from unclamped` -> `arenaFlexMain_clamped_redistributes` (`:87`)
  - `R4 pointwise damage soundness` -> `cullSubtreeDamage_covers_px`, `cull_dirty_root_covers` (`:238,245`)
  - `R5 quiescence: all-clean means zero redraw` -> `allClean_no_redraw` (`:174`)
  - `R6 LRU bounded` -> `lru_bounded` (`:319`)
  - `R7 LRU sound under CollisionFreeOn` -> `lru_empty_inv`, `lru_insert_preserves`, `lru_lookup_sound` (`:278,284,294`)
  - `R8 sequence conservation` -> `coalesceBatches_preserves_order` (`:356`)
- **Reachable positive trace:** a dirty root leaf covers every pixel of its device rect (`cull_dirty_root_covers`). `lru_touch_hit` hits and stays within `cap`.
- **Epistemic boundary:**
  - **Proved:** R1–R8.
  - **Counterexample / mutant-refuted:** a constant hash returns the wrong value (`lru_lookup_collision_negWitness`, `:311`). The `mod2Hash` bucket mutant does the same (`MutantSuiteV2`).
  - **Unchecked:** that the Wave 1 runtime calls these functions; GPU upload; the real span hash.
  - **Outside scope:** pixel parity (Wave 3) and the order of overlapping clipped batches beyond `orderSafe`.

### Spec Card: Wave 2 widget kit — `LeanUI.V2.WidgetSpec` (`Spec/WidgetKitSpec.lean`, `Widgets/Composer.lean`)
- **Intent & violation harm:** Scrolling, focus, IME, sidebar, and code views keep the user's place. A bug here jumps the anchor, lets focus escape a modal, paints a halo, parks the caret past the text, or slices past the file.
- **Requirement mapping:**
  - `R1 prepend/append keep the anchor (0 jumps)` -> `reanchor_prepend_viewport`, `reanchor_append_unpinned_viewport`, `reanchor_append_pinned` (`WidgetKitSpec.lean:25,43,37`)
  - `R2 modal focus-trap confinement` -> `request_granted_confined`, `request_refused_keeps` (`:51,61`)
  - `R3 quiet 1px focus, zero halo` -> `quiet_focus_border` (`:81`)
  - `R4 real ComposerBuffer IME and undo` -> `insertText_nonempty`, `ime_cursor_in_range`, `ime_preedit_recorded`, `undo_restores_insert` (`:88,122,139,153`)
  - `R5 SidebarTree DFS flatten and toggle` -> `visible_root_first`, `expanded_shows_subtree`, `collapsed_hides_children`, `toggle_involutive`, `toggle_frame` (`:194,199,206,182,189`)
  - `R6 CodeBlock/DiffViewer bounds` -> `clampLineSlice_bounds`, `hunks_sorted_monotone` (`:217,231`)
  - `R7 RichText span cache` -> `span_cache_bounded`, `span_lookup_agrees` (`:240,247`)
- **Reachable positive trace:** `clampPaletteIndex 0 i = 0` (`clampPalette_empty`). In `MutantSuiteV2`, `"ab"` + commit `"Z"` + undo gives back `"ab"` with the caret at `1` (`undo_single_keeps`).
- **Epistemic boundary:**
  - **Proved:** R1–R7. R4 is proved against the shipped `ComposerBuffer`, not a model.
  - **Counterexample / mutant-refuted:** frozen prepend, trap-blind request, halo chrome, unclamped caret (`MutantSuiteV2`).
  - **Unchecked:** Wayland `zwp-text-input-v3` delivery, font rasterization, palette contents. Multi-byte IME deletes (`delBefore`/`delAfter > 0`) are not covered.
  - **Outside scope:** switching theme at runtime and lavapipe parity.

### Spec Card: LeanUI.Kit Multi-Select — `LeanUI.Kit.SelectionSpec` (`Spec/SelectionSpec.lean`, `Kit/Selection.lean`)
- **Intent & violation harm:** 1D sidebar trees and 2D photo/camera grids share one pure multi-selection reducer. A bug here drops bulk-selected items on right-click, loses the Shift-click pivot row across consecutive range clicks, leaves deleted items selected, dims copied items as if cut, or steps out of bounds in a 2D grid.
- **Requirement mapping:**
  - `R1 plain click exclusivity` -> `plainClick_singleton` (`SelectionSpec.lean:17`)
  - `R2 Cmd/Ctrl-click toggle membership & involution` -> `toggleClick_mem_iff`, `toggleClick_twice_mem` (`:23,36`)
  - `R3 Shift-click contiguous range & anchor stability` -> `mem_contiguousSlice_subset`, `contiguousSlice_endpoints`, `contiguousSlice_index_iff`, `shiftClick_preserves_valid_anchor`, `shiftClick_includes_both` (`:46,72,90,115,122`)
  - `R4 right-click inside preservation vs outside auto-clear` -> `contextClick_inside_preserves`, `contextClick_outside_clears` (`:135,141`)
  - `R5 Cut vs Copy dimming, Escape reset & visibility pruning` -> `markCut_isCut_iff`, `markCopy_never_dims`, `escapeReset_clears_and_collapses`, `pruneToVisible_sound` (`:148,153,158,166`)
  - `R6 2D grid navigation bounds` -> `gridStep2D_zero`, `gridStep2D_in_bounds` (`:173,177`)
- **Reachable positive trace:** `[10, 20, 30]` selected via plain-click `10` + Shift-click `30`, then right-click `20` preserves `[10, 20, 30]` (`contextClickAlwaysClear_drops_multi_negWitness`).
- **Epistemic boundary:**
  - **Proved:** R1–R6 against the shipped polymorphic `LeanUI.Kit.SelectionState` and `gridStep2D`.
  - **Counterexample / mutant-refuted:** right-click always-clear (`contextClickAlwaysClear_drops_multi_negWitness`) and anchor-overwriting Shift-click (`shiftClickOverwriteAnchor_loses_pivot_negWitness`) in `MutantSuiteV2`.
  - **Unchecked:** Wayland modifier bit translation (`Wayland.lean`).
  - **Outside scope:** persistence of selection across process restarts.

### Spec Card: mutants — `LeanUI.V2.Mutant` (`Spec/MutantSuiteV2.lean`)
- **Intent & violation harm:** Each mutant is a plausible wrong implementation. Each `_negWitness` shows both sides on one concrete input: the reference keeps the contract and the mutant breaks it.
- **Requirement mapping:**
  - `R1 frozen prepend jumps` -> `reanchorPrependFrozen_jumps_negWitness` (`MutantSuiteV2.lean:22`)
  - `R2 bucket-modulo hash mod2Hash n = (n % 2).toUInt64 collides 1 and 3` -> `mod2Hash_collision_negWitness` (`:33`)
  - `R3 trap-blind focus escapes` -> `requestNoTrap_escapes_negWitness` (`:58`)
  - `R4 halo chrome` -> `haloChrome_negWitness` (`:68`)
  - `R5 unclamped caret` -> `applyImeUnclamped_negWitness` (`:78`)
- **Reachable positive trace:** with the collision-free `idHash`, lookups return `10` for key `1` and `20` for key `2` (`idHash_lookup_keeps`, `:44`).
- **Epistemic boundary:**
  - **Proved:** R1–R5 and the positive traces.
  - **Counterexample / mutant-refuted:** the five mutants.
  - **Unchecked:** none in this shard.
  - **Outside scope:** mutants of the v1 kernel (`MutantSuite`).

## Wave 3 Verification & Benchmark Receipts

Measured on `babylon` (8 vCPU, lavapipe `VK_ICD_FILENAMES=lvp_icd*.json`, `LEANUI_REQUIRE_GPU=1`) from the merged `feat/lean-ui-v2` tree.

### E2E `scripts/bench_desktop.sh --runs 20`

`error_count = 0` on both. `work_units` counts the harness's 20 outer runs times the inner `--bench 20` iterations.

| metric | v1 baseline | v2 candidate |
| --- | --- | --- |
| work_units | 200 | 400 |
| error_count | 0 | 0 |
| cold_ms | 6.23 | 5.4 |
| rss_mib | 14.25 | 13.97 |
| p50_ms | 2.60 | 2.8 |
| p99_ms | 5.97 | 3.19 |
| raw_draws -> coalesced_batches | — | 2680 -> 2200 |

### 36-screen CPU-raster vs Vulkan 1.3 (`lavapipe`) offscreen PNG parity

`orb-desktop-demo --headless-golden-all <cpu> --gpu-readback <gpu>` then `scripts/diff_goldens.py --min-ssim 0.985 --require 36`: **36/36 pairs pass**, `min SSIM = 0.999895`, `median SSIM = 0.999985`, `mean SSIM = 0.999978`, `max |Δ| ≤ 2` per channel. Worst pair: `04_mission_split_diff_dark_1x.png`.

### `lean-native` hybrid benchmark of `LeanUI/Kernel.lean`

`Th0rgal/lean-native@28bfb58caa2d69a3960a5af16be5947a1ac0ec8a --backend=hybrid`. `backend-plan`: `10` proved native / `74` stock-C fallback. `11` runs × `2,000,000` work_units, `error_count = 0`, checksum `1469598104434664328`. Stock C `p50 = 185 ms, p99 = 284 ms`; `--backend=hybrid` `p50 = 180 ms [1.03x], p99 = 239 ms [-15.8%]`.

### Spec audit & hygiene

`turbo-lean --json audit-spec --require-nonempty` on all 10 `lean/LeanUI/Spec/*.lean` shards: **10/10 `ok: true`, 233/233 tight, 0 vacuous, 0 trivial**. Every `c/*.c` stays `≤ 220` LOC (198, 206, 211, 218); no `.rs`/`.cpp`/`.cc`/`.cxx`; `0` `sorry`, `0` `native_decide`.
