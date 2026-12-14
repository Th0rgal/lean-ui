import LeanUI.Defs
import LeanUI.Spec.PointerInputSpec
/-!
# StagePartitionSpec — Fractional-Scale Stage Partition, Subpixel Rounding & Implicit Pointer Grab

## Human Spec Card (`formal-specs` Summit Standard)
- **Pinned target**: `Th0rgal/lean-ui` (base `6ebce915ce2d`, covering `Kit/AppShell.lean`,
  `LeanUI.WebView.Session`, and `webview-host/host_input.c`).
- **Intent**:
  1. At fractional Wayland scales (e.g. `m2air` `scale120 = 192` = `1.6x`) and arbitrary resizable
     sidebar widths (`160..420 px`, including non-multiples of `5` like `221 px`), the shared
     integer device boundary `B = min devW (sidebarDevW scale120 visible logicalW)` partitions
     `[0, devW)` into disjoint, exhaustive half-open intervals `[0, B)` (native sidebar) and
     `[B, devW)` (WebView stage) with `0`-pixel gap and `0`-pixel overlap.
  2. Converting Wayland `SubPx` (`1/64` logical px) to device pixels via round-to-nearest eliminates
     the systematic `-0.5..-1.0 dev px` left/up truncation bias of floor division.
  3. An active pointer drag (`ImplicitGrab`) started in `sidebar`, `divider`, or `webStage` routes
     all subsequent `move` and terminal `release` events exclusively to that origin pane even when
     the cursor crosses `x < B` or `x ≥ B`, and releases cleanly on button-up or focus loss.
- **Reachable positive trace**: At `devW = 2560`, `scale120 = 192`, `sidebarW = 221`, `B = 354`:
  press in `webStage` at `x = 400` -> drag to `x = 120` (`< 354`) routes `webStage` move with
  signed stage-local `x = -234` -> release at `x = 120` delivers `webStage` button-up and
  clears grab (`grab = none`).
- **Proved** (grab clearing leaves the last focused pane unchanged in the model):
  `stage_partition_exhaustive_disjoint`, `stage_widths_sum_to_devW`,
  `roundSubToDev_unbiased_at_exact_pixel`, `grab_locks_drag_across_divider`,
  `grab_clears_on_release_and_focus_loss`.
- **Mutant-refuted**:
  - `mutant_independent_rounding_exceeds_devW` (Quorum Q4 counterexample: rounding sidebar and stage
    logical widths independently at `1.6x` produces `2 + 2 = 4 > 3 = devW`!).
  - `mutant_ungrabbed_move_drops_web_selection_over_sidebar` (Bug L8: routing moves by current `x`
    instead of active grab drops WebKit drag-selection when crossing into `x < 353`).
- **TCB / Outside scope**: `WPEPlatform` `positionFromEvent` internal `IntPoint` cast.
-/

namespace LeanUI.Spec.StagePartitionSpec

open LeanUI.Spec.PointerInputSpec (sidebarDevW)

/-- Clamped device-pixel split boundary `B ∈ [0, devW]` shared by native SDF clip & WPE blit. -/
def stageSplitDevX (devW scale120 : Nat) (visible : Bool) (sidebarLogicalW : Nat) : Nat :=
  min devW (sidebarDevW scale120 visible sidebarLogicalW)

/-- Native sidebar device width (`B`) and WebView stage device width (`devW - B`). -/
def stagePaneWidths (devW scale120 : Nat) (visible : Bool) (sidebarLogicalW : Nat) : Nat × Nat :=
  let b := stageSplitDevX devW scale120 visible sidebarLogicalW
  (b, devW - b)

/-- Unbiased round-to-nearest conversion from Wayland `SubPx` (`1/64` logical px) to device pixels
    at `scale120` (`1 dev px = 7680` scaled sub-units). -/
def roundSubToDev (scale120 : Nat) (subCoord : Int) : Int :=
  (subCoord * (scale120 : Int) + 3840) / 7680

/-- Target pane owning pointer events in a hybrid `AppShell` + `WebView` window. -/
inductive GrabTarget where
  | sidebar
  | divider
  | webStage
  deriving DecidableEq, Repr

/-- Implicit pointer grab state across `Sidebar | Divider | WebStage`. -/
structure GrabState where
  active : Option GrabTarget := none
  webFocused : Bool := false
  deriving DecidableEq, Repr

/-- Hit-test which pane owns an ungrabbed press at device coordinate `dx` given split `splitX`
    and divider grab half-width `divHalfDev`. -/
def classifyPressTarget (visible : Bool) (splitX divHalfDev : Nat) (dx : Int) : GrabTarget :=
  if !visible then .webStage
  else if Int.natAbs (dx - (splitX : Int)) ≤ divHalfDev then .divider
  else if dx < (splitX : Int) then .sidebar
  else .webStage

/-- Route a pointer button-down: establishes implicit grab on the hit pane. -/
def routePress (st : GrabState) (visible : Bool) (splitX divHalfDev : Nat) (dx : Int) :
    GrabState × GrabTarget :=
  match st.active with
  | some g => (st, g)
  | none =>
    let t := classifyPressTarget visible splitX divHalfDev dx
    ({ st with active := some t, webFocused := decide (t = .webStage) }, t)

/-- Route a pointer move: stays locked to `st.active` if a button grab is held, otherwise follows
    hover classification. -/
def routeMove (st : GrabState) (visible : Bool) (splitX divHalfDev : Nat) (dx : Int) :
    GrabTarget :=
  match st.active with
  | some g => g
  | none => classifyPressTarget visible splitX divHalfDev dx

/-- Route a primary button release: delivers terminal release to the grabbed owner and clears grab. -/
def routeRelease (st : GrabState) (visible : Bool) (splitX divHalfDev : Nat) (dx : Int) :
    GrabState × GrabTarget :=
  let owner := match st.active with
    | some g => g
    | none => classifyPressTarget visible splitX divHalfDev dx
  ({ st with active := none }, owner)

/-- Window focus loss clears any active implicit pointer grab. -/
def routeFocusLoss (st : GrabState) : GrabState :=
  { st with active := none }

/-! ## Core Correctness Theorems -/

/-- Exact width conservation: native sidebar device width and WebView stage device width always sum
    to `devW` with zero overlap and zero missing pixels across all fractional scales and widths. -/
theorem stage_widths_sum_to_devW (devW scale120 : Nat) (visible : Bool) (sidebarW : Nat) :
    let (sbW, webW) := stagePaneWidths devW scale120 visible sidebarW
    sbW + webW = devW := by
  dsimp [stagePaneWidths, stageSplitDevX]
  omega

/-- Half-open interval partition: every device pixel `x ∈ [0, devW)` belongs to either the sidebar
    `[0, B)` or the WebView stage `[B, devW)`, and never both. -/
theorem stage_partition_exhaustive_disjoint
    (devW scale120 : Nat) (visible : Bool) (sidebarW : Nat) (x : Int)
    (h0 : 0 ≤ x) (hw : x < (devW : Int)) :
    let b : Int := stageSplitDevX devW scale120 visible sidebarW
    ((0 ≤ x ∧ x < b) ∨ (b ≤ x ∧ x < (devW : Int))) ∧
      ¬ ((0 ≤ x ∧ x < b) ∧ (b ≤ x ∧ x < (devW : Int))) := by
  dsimp [stageSplitDevX]
  omega

/-- Unbiased exact-pixel identity: at `1.6x` (`scale120 = 192`), any `5 k` logical pixel coordinate
    (`subCoord = 64 * (5 * k)`) maps to exact device pixel `8 * k` without off-by-one drift. -/
theorem roundSubToDev_unbiased_at_exact_pixel (k : Int) :
    roundSubToDev 192 (64 * (5 * k)) = 8 * k := by
  unfold roundSubToDev
  omega

/-- Implicit grab continuity: once a drag begins in `webStage` (or `divider`/`sidebar`), every
    subsequent `routeMove` — even after crossing `dx < splitX` into the sidebar — stays routed to
    that exact origin pane until `routeRelease`. -/
theorem grab_locks_drag_across_divider
    (visible : Bool) (splitX divHalfDev : Nat) (pressX moveX releaseX : Int) :
    let (st1, downOwner) := routePress {} visible splitX divHalfDev pressX
    let moveOwner := routeMove st1 visible splitX divHalfDev moveX
    let (st2, upOwner) := routeRelease st1 visible splitX divHalfDev releaseX
    moveOwner = downOwner ∧ upOwner = downOwner ∧ st2.active = none := by
  dsimp [routePress, routeMove, routeRelease]
  exact ⟨rfl, rfl, rfl⟩

/-- Button release and focus loss clear the active grab. -/
theorem grab_clears_on_release_and_focus_loss
    (st : GrabState) (visible : Bool) (splitX divHalfDev : Nat) (dx : Int) :
    (routeRelease st visible splitX divHalfDev dx).1.active = none ∧
      (routeFocusLoss st).active = none := by
  simp [routeRelease, routeFocusLoss]

/-! ## Two-Sided Mutant Refutations (Quorum Q4 & Bug L8) -/

/-- Quorum Q4 Mutant: rounds sidebar logical width and remaining stage logical width independently
    to device pixels at `scale120` instead of partitioning `devW` at `B`. -/
def mutantIndependentPaneRounding (scale120 logW sbLogW : Nat) : Nat × Nat :=
  let roundPx (p : Nat) : Nat := (p * scale120 + 60) / 120
  (roundPx sbLogW, roundPx (logW - sbLogW))

/-- Quorum Q4 Refutation: at `1.6x` (`scale120 = 192`), `logW = 2` (`devW = 3`), `sbLogW = 1`,
    independently rounding both panes yields `2 + 2 = 4 ≠ 3` (`1 dev px` overlap!), whereas
    `stagePaneWidths 3 192 true 1` yields `2 + 1 = 3`. -/
theorem mutant_independent_rounding_exceeds_devW :
    let (mSb, mWeb) := mutantIndependentPaneRounding 192 2 1
    let (fSb, fWeb) := stagePaneWidths 3 192 true 1
    mSb + mWeb = 4 ∧ fSb + fWeb = 3 := by
  decide

/-- Bug L8 Mutant (`ScribeDesktop/Main.lean` on `main`): routes pointer moves by instantaneous `dx`
    without holding an implicit pointer grab across `splitX = 352` (`220 px @ 1.6x`). -/
def mutantUngrabbedMove (visible : Bool) (splitX divHalfDev : Nat) (dx : Int) : GrabTarget :=
  classifyPressTarget visible splitX divHalfDev dx

/-- Bug L8 Refutation: starting a text selection drag inside WebKit at `dx = 420` and dragging left
    to `dx = 180` (`< 352`) switches target to `.sidebar` under `mutantUngrabbedMove` (dropping the
    WebKit selection drag!), whereas `routePress` + `routeMove` keeps `.webStage`. -/
theorem mutant_ungrabbed_move_drops_web_selection_over_sidebar :
    let (st1, _) := routePress {} true 352 6 420
    mutantUngrabbedMove true 352 6 180 = .sidebar ∧
      routeMove st1 true 352 6 180 = .webStage := by
  decide

end LeanUI.Spec.StagePartitionSpec
