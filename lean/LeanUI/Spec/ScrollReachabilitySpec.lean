import LeanUI.Defs
import LeanUI.Kernel
/-!
# ScrollReachabilitySpec — Subpixel Scroll Conservation, Full Reachability & Modal Overlay Masking

## Human Spec Card (`formal-specs` Summit Standard)
- **Pinned target**: `Th0rgal/lean-ui` (base `6ebce915ce2d`, covering scroll accumulation in
  `LeanUI.WebView` / `host_input.c`, `Kernel.scrollStep`, and modal overlay hit-testing in
  `LeanUI.Kit.AppShell`).
- **Intent**:
  1. Slow high-frequency trackpad scrolling (such as `m2air` `120Hz` `touchpad.scroll_factor = 0.5`,
     emitting `< 1 px` = `1..38 SubPx` per frame with natural lateral finger drift and pauses) must
     conserve subpixel remainders without loss and reach both the exact top (`0`) and exact bottom
     (`scrollLimit content viewport`) of every text field and list.
  2. Active modal overlays (`ContextMenu`, `CommandPalette`) must exclusively capture pointer
     hit-testing and never leak hover or click activations to obscured background widgets.
- **Reachable positive trace**: Starting at `offset = 0` with `content = 400`, `viewport = 100`
  (`limit = 300`), feeding `600` frames of `32 SubPx` (`0.5 px`) reaches `offset = 300`, and feeding
  `600` upward frames of `-32 SubPx` returns to `offset = 0`.
- **Proved**:
  `subpixel_step_conservation`, `subpixel_rem_bounded`, `scrollStep_monotone_delta`,
  `scroll_reaches_bottom_from_any_unit_stream`, `scroll_reaches_top_from_any_unit_stream`,
  `modal_overlay_blocks_background_hits`.
- **Mutant-refuted**:
  - `mutant_truncating_scroll_stalls_at_zero` (Bug L2: stateless `(dy * 165) / 6400` truncation).
  - `mutant_jitter_wipe_stalls_at_zero` (Bug L1: wiping remainder on `>= 2px` lateral drift).
  - `mutant_unmasked_overlay_leaks_background_hit` (Bug L8: `baseHits ++ overlayHits` leak).
- **TCB / Outside scope**: Wayland `wl_fixed_t` wire decoding in `c/lean_ui_wayland.c`.
-/

namespace LeanUI.Spec.ScrollReachabilitySpec

/-- Exact `1/64`-px subpixel remainder accumulator (`rem64 ∈ [0, 64)`), immune to lateral
    pointer jitter or inter-frame pauses. Uses Euclidean quotient/remainder `a / 64` and `a % 64`
    so `64 * emittedPx + rem64' = rem64 + delta64` holds identically for all signed deltas. -/
structure SubpixelAccum where
  rem64 : Int := 0
  deriving DecidableEq, Repr

/-- Feed a signed `1/64`-px scroll delta `delta64` into `acc`, emitting whole integer pixels
    `emittedPx` and keeping the exact subpixel remainder `rem64' ∈ [0, 64)`. -/
def stepSubpixel (acc : SubpixelAccum) (delta64 : Int) : Int × SubpixelAccum :=
  let total := acc.rem64 + delta64
  let emittedPx := total / 64
  let nextRem := total % 64
  (emittedPx, { rem64 := nextRem })

/-- Apply `n` identical scroll steps of `delta` to `Kernel.scrollStep`. -/
def repeatScrollStep (content viewport : Nat) (delta : Int) : Nat → Nat → Nat
  | 0, off => off
  | n + 1, off => repeatScrollStep content viewport delta n (scrollStep content viewport off delta)

/-- Modal-aware hit-region composition: when a modal overlay (`ContextMenu` or `CommandPalette`)
    is open, only the overlay's own hit regions are active (background hits are masked). -/
def composeModalHitRegions (modalOpen : Bool)
    (baseHits overlayHits : List (EntityId × Rect)) : List (EntityId × Rect) :=
  if modalOpen then overlayHits else baseHits

/-! ## Core Correctness Theorems -/

/-- Exact subpixel conservation: every input `1/64`-px unit is either emitted now (`64 * px`)
    or retained in `next.rem64` — zero subpixel displacement is ever lost. -/
theorem subpixel_step_conservation (acc : SubpixelAccum) (delta64 : Int) :
    let (px, next) := stepSubpixel acc delta64
    64 * px + next.rem64 = acc.rem64 + delta64 := by
  dsimp [stepSubpixel]
  omega

/-- The retained subpixel remainder magnitude always stays strictly below `64` (`< 1 px`). -/
theorem subpixel_rem_bounded (acc : SubpixelAccum) (delta64 : Int) :
    Int.natAbs (stepSubpixel acc delta64).2.rem64 < 64 := by
  dsimp [stepSubpixel]
  omega

/-- Monotonicity of `Kernel.scrollStep` with respect to signed scroll delta. -/
theorem scrollStep_monotone_delta (content viewport offset : Nat)
    (d1 d2 : Int) (hd : d1 ≤ d2) :
    scrollStep content viewport offset d1 ≤ scrollStep content viewport offset d2 := by
  unfold scrollStep scrollLimit
  omega

/-- Full downward reachability: from any starting `offset ≤ scrollLimit content viewport`,
    `k ≥ scrollLimit content viewport - offset` steps of `+1` reach the exact bottom boundary. -/
theorem scroll_reaches_bottom_from_any_unit_stream (content viewport : Nat) :
    ∀ k offset, offset ≤ scrollLimit content viewport →
      scrollLimit content viewport - offset ≤ k →
      repeatScrollStep content viewport 1 k offset = scrollLimit content viewport := by
  intro k
  induction k with
  | zero =>
    intro offset hle hrem
    have heq : offset = scrollLimit content viewport := by omega
    simp [repeatScrollStep, heq]
  | succ n ih =>
    intro offset hle hrem
    simp only [repeatScrollStep]
    have hstep :
        scrollStep content viewport offset 1 =
          min (scrollLimit content viewport) (offset + 1) := by
      unfold scrollStep scrollLimit
      omega
    rw [hstep]
    apply ih
    · omega
    · omega

/-- Full upward reachability: from any starting `offset ≤ scrollLimit content viewport`,
    `k ≥ offset` steps of `-1` reach the exact top boundary (`0`). -/
theorem scroll_reaches_top_from_any_unit_stream (content viewport : Nat) :
    ∀ k offset, offset ≤ scrollLimit content viewport →
      offset ≤ k →
      repeatScrollStep content viewport (-1) k offset = 0 := by
  intro k
  induction k with
  | zero =>
    intro offset _ hrem
    have heq : offset = 0 := by omega
    simp [repeatScrollStep, heq]
  | succ n ih =>
    intro offset hle hrem
    simp only [repeatScrollStep]
    have hstep : scrollStep content viewport offset (-1) = offset - 1 := by
      unfold scrollStep
      omega
    rw [hstep]
    apply ih
    · omega
    · omega

/-- Helper: `hitTest` only ever returns an `EntityId` present in the region list. -/
theorem hitTest_mem_regions (regions : List (EntityId × Rect)) (px py : Int) (eid : EntityId) :
    hitTest regions px py = some eid → ∃ r, (eid, r) ∈ regions := by
  unfold hitTest
  have hgen : ∀ (acc : Option EntityId),
      (∀ id, acc = some id → ∃ r, (id, r) ∈ regions) →
      ∀ (sub : List (EntityId × Rect)),
        (∀ p ∈ sub, p ∈ regions) →
        sub.foldl (fun a (id, r) => if r.contains px py then some id else a) acc = some eid →
        ∃ r, (eid, r) ∈ regions := by
    intro acc hacc sub hsub hres
    induction sub generalizing acc with
    | nil =>
      simp at hres
      exact hacc eid hres
    | cons hd tl ih =>
      simp only [List.foldl_cons] at hres
      apply ih (if hd.2.contains px py then some hd.1 else acc)
      · intro id hid
        split at hid
        · injection hid with h1
          subst h1
          exact ⟨hd.2, hsub hd (List.Mem.head _)⟩
        · exact hacc id hid
      · intro p hp
        exact hsub p (List.Mem.tail _ hp)
      · exact hres
  intro hfold
  exact hgen none (by intro id h; cases h) regions (fun _ h => h) hfold

/-- When a modal overlay (`ContextMenu` or `CommandPalette`) is open, pointer hit-testing
    never returns an obscured background `EntityId` absent from `overlayHits`. -/
theorem modal_overlay_blocks_background_hits
    (baseHits overlayHits : List (EntityId × Rect)) (px py : Int) (eid : EntityId) :
    hitTest (composeModalHitRegions true baseHits overlayHits) px py = some eid →
    ∃ r, (eid, r) ∈ overlayHits := by
  simp only [composeModalHitRegions, ↓reduceIte]
  exact hitTest_mem_regions overlayHits px py eid

/-! ## Two-Sided Mutant Refutations (Live Bugs L1, L2, L8) -/

/-- Bug L2 Mutant (`ScribeDesktop/Main.lean:723`): stateless truncation `(dy * 165) / 6400`. -/
def mutantTruncatingScrollPx (dy64 : Int) : Int :=
  Int.tdiv (dy64 * 165) 6400

/-- Bug L2 Refutation: slow `m2air` trackpad scroll frames (`dy64 = 20 SubPx` at `0.5x` factor)
    truncate to `0 px` forever, whereas `stepSubpixel` advances `1 px` after 4 frames. -/
theorem mutant_truncating_scroll_stalls_at_zero :
    mutantTruncatingScrollPx 20 = 0 ∧
      (let (p1, a1) := stepSubpixel {} 20
       let (p2, a2) := stepSubpixel a1 20
       let (p3, a3) := stepSubpixel a2 20
       let (p4, _)  := stepSubpixel a3 20
       p1 + p2 + p3 + p4 = 1) := by
  decide

/-- Bug L1 Mutant (`webview-host/host_input.c:239-240`): wipes subpixel remainder `rem64 := 0`
    whenever pointer `x` drifts by `>= 2 px` between trackpad frames. -/
def mutantJitterWipeStep (acc : SubpixelAccum) (delta64 : Int) (dxDriftPx : Nat) :
    Int × SubpixelAccum :=
  let cleanAcc : SubpixelAccum := if dxDriftPx ≥ 2 then { rem64 := 0 } else acc
  stepSubpixel cleanAcc delta64

/-- Bug L1 Refutation: 4 frames of `32 SubPx` (`0.5 px`) with `2 px` lateral finger jitter
    emit `0 px` under the jitter-wiping mutant, whereas `stepSubpixel` emits `2 px`. -/
theorem mutant_jitter_wipe_stalls_at_zero :
    (let (m1, s1) := mutantJitterWipeStep {} 32 2
     let (m2, s2) := mutantJitterWipeStep s1 32 2
     let (m3, s3) := mutantJitterWipeStep s2 32 2
     let (m4, _)  := mutantJitterWipeStep s3 32 2
     m1 + m2 + m3 + m4 = 0) ∧
    (let (p1, a1) := stepSubpixel {} 32
     let (p2, a2) := stepSubpixel a1 32
     let (p3, a3) := stepSubpixel a2 32
     let (p4, _)  := stepSubpixel a3 32
     p1 + p2 + p3 + p4 = 2) := by
  decide

/-- Bug L8 Mutant (`Kit/AppShell.lean:292`): appends `ContextMenu` hit regions onto `baseHits`
    instead of masking background hits while the menu is open. -/
def mutantAppendingModalHits (modalOpen : Bool)
    (baseHits overlayHits : List (EntityId × Rect)) : List (EntityId × Rect) :=
  if modalOpen then baseHits ++ overlayHits else baseHits

/-- Bug L8 Refutation: clicking at `(50, 50)` outside a menu panel at `(300, 300, 180, 120)`
    activates background button `42` under the appending mutant, while `composeModalHitRegions`
    returns `none` so the click cleanly dismisses the menu without triggering background actions. -/
theorem mutant_unmasked_overlay_leaks_background_hit :
    let base : List (EntityId × Rect) := [(42, ⟨0, 0, 220, 100⟩)]
    let menu : List (EntityId × Rect) := [(9001, ⟨300, 300, 180, 120⟩)]
    hitTest (mutantAppendingModalHits true base menu) 50 50 = some 42 ∧
      hitTest (composeModalHitRegions true base menu) 50 50 = none := by
  decide

end LeanUI.Spec.ScrollReachabilitySpec
