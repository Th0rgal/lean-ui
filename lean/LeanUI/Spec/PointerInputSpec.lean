/-!
# PointerInputSpec — Formal Contracts for WebView Pointer Coordinates, Resize Reset & Drag Fidelity

Models the `LeanUI` → `WpeShell` → `orb-webview-host` (`host_view.c` / `host_input.c`) pointer
pipeline and state machine, and proves the invariants that prevent cursor/selection drift:

1. **No press relocation** (`press_never_relocates`): a pointer-down event is always dispatched at
   the incoming cursor `(x, y)`, never relocated onto `lastClick`.
2. **No synthetic re-anchor on drag** (`move_never_emits_synthetic_button`): pointer motion never
   synthesizes an extra `buttonUp` + `buttonDown(count=1)` pair, which would turn a drag into
   WebKit text drag-and-drop (`PageClientImpl::startDrag` → `View::updateDrag`).
3. **Resize clears click history** (`resize_clears_click_history`, `press_after_resize_is_single_click`):
   window resize or display-scale change resets `lastClickMs`, `pressActive`, and `pressDragging`
   so a post-resize click is always single-click (`count = 1`) at the exact cursor.
4. **Blit/input origin alignment** (`pane_blit_input_aligned`): the WebView pane blit X origin
   `sidebarDevW` matches the X offset subtracted from pointer coordinates identically.
5. **Fractional & integer scale consistency** (`wpeScale_integer`, `wpeScale_fractional_1_6`):
   integer `scale120` uses `wpeScale = scale120 / 120`, while fractional `scale120` (such as
   `192` = `1.6x`) keeps `wpeScale = 1` and passes device coordinates 1:1 to WebKit page zoom.
6. **Mutant refutation** (`mutant_relocating_press_violates_cursor_fidelity`): proves the pre-fix
   relocating `onPress` mutant violates `press_never_relocates` on a concrete `1.6x` witness.
-/
namespace LeanUI.Spec.PointerInputSpec

/-- Logical sidebar width in device pixels at `scale120` (mirrors `WpeShell.sidebarDevW`). -/
def sidebarDevW (scale120 : Nat) (visible : Bool) (logicalW : Nat) : Nat :=
  if visible then logicalW * scale120 / 120 else 0

/-- Pane-local X coordinate forwarded to `orb-webview-host` for a device cursor `dx`. -/
def paneLocalX (scale120 : Nat) (visible : Bool) (logicalW : Nat) (dx : Int) : Int :=
  dx - (sidebarDevW scale120 visible logicalW : Int)

/-- WebView blit X origin on the Vulkan framebuffer (mirrors `WpeShell.lean` scene blit). -/
def webviewBlitOriginX (scale120 : Nat) (visible : Bool) (logicalW : Nat) : Int :=
  (sidebarDevW scale120 visible logicalW : Int)

/-- Integer WPE toplevel scale: `scale120 / 120` when exact integer, `1` when fractional
    (mirrors `host_view.c:orb_view_resize`). -/
def wpeScaleInt (scale120 : Nat) : Nat :=
  let s := if scale120 == 0 then 120 else scale120
  if s % 120 == 0 then s / 120 else 1

/-- Dispatched WPE pointer events modeled by `host_input.c`. -/
inductive DispatchedEvent where
  | move (x y : Int)
  | buttonDown (x y : Int) (count : Nat)
  | buttonUp (x y : Int)
  deriving DecidableEq, Repr

/-- Pointer click/drag state kept across events in `host_input.c`. -/
structure PointerState where
  lastClickX : Int := 0
  lastClickY : Int := 0
  lastClickMs : Nat := 0
  lastClickBtn : Nat := 0
  pressX : Int := 0
  pressY : Int := 0
  pressActive : Bool := false
  pressDragging : Bool := false
  deriving DecidableEq, Repr

/-- Whether two presses qualify as a multi-click within the clickpad drift window
    (`<= 420 ms`, `<= dxTol`, `<= dyTol`). -/
def isMultiClick (st : PointerState) (btn t : Nat) (x y dxTol dyTol : Int) : Bool :=
  st.lastClickBtn == btn &&
  st.lastClickMs > 0 &&
  t ≥ st.lastClickMs &&
  t - st.lastClickMs ≤ 420 &&
  Int.natAbs (x - st.lastClickX) ≤ dxTol.toNat &&
  Int.natAbs (y - st.lastClickY) ≤ dyTol.toNat

/-- Pure model of `orb_input_reset_resize` (`host_input.c` / `host_view.c`). -/
def onResize (st : PointerState) : PointerState :=
  { st with lastClickMs := 0, lastClickBtn := 0, pressActive := false, pressDragging := false }

/-- Pure model of `ORB_WV_IN_BUTTON` (down) in `host_input.c`: keeps exact cursor `(x, y)` and
    preserves multi-click `count` without relocating the press. -/
def onPress (st : PointerState) (btn t : Nat) (x y dxTol dyTol : Int) (wpeCnt : Nat) :
    PointerState × List DispatchedEvent :=
  let multi := isMultiClick st btn t x y dxTol dyTol
  let count := if multi then (if wpeCnt > 1 then wpeCnt else 2) else 1
  let st' : PointerState := {
    st with
    lastClickX := x
    lastClickY := y
    lastClickBtn := btn
    lastClickMs := t
    pressX := if btn == 1 then x else st.pressX
    pressY := if btn == 1 then y else st.pressY
    pressActive := if btn == 1 then true else st.pressActive
    pressDragging := if btn == 1 then false else st.pressDragging
  }
  (st', [.buttonDown x y count])

/-- Pure model of `ORB_WV_IN_MOVE` in `host_input.c`: suppresses tiny press wobble and otherwise
    dispatches a single `move` without synthesizing `buttonUp`/`buttonDown`. -/
def onMove (st : PointerState) (x y : Int) (wobbleTol : Nat) :
    PointerState × List DispatchedEvent :=
  if st.pressActive && !st.pressDragging then
    if Int.natAbs (x - st.pressX) + Int.natAbs (y - st.pressY) ≤ wobbleTol then
      (st, [])
    else
      ({ st with pressDragging := true }, [.move x y])
  else
    (st, [.move x y])

/-- Pure model of `ORB_WV_IN_BUTTON` (up) in `host_input.c`. -/
def onRelease (st : PointerState) (btn : Nat) (x y : Int) :
    PointerState × List DispatchedEvent :=
  if btn == 1 then
    let (rx, ry) := if st.pressActive && !st.pressDragging then (st.pressX, st.pressY) else (x, y)
    ({ st with pressActive := false, pressDragging := false }, [.buttonUp rx ry])
  else
    (st, [.buttonUp x y])

/-! ## Core Correctness Theorems -/

/-- Blit/input alignment: adding the WebView blit X origin back to the pane-local pointer X
    always recovers the exact device cursor X. -/
theorem pane_blit_input_aligned (scale120 : Nat) (visible : Bool) (logicalW : Nat) (dx : Int) :
    webviewBlitOriginX scale120 visible logicalW + paneLocalX scale120 visible logicalW dx = dx := by
  unfold webviewBlitOriginX paneLocalX
  omega

/-- Hidden sidebar always produces zero X offset for both blit and pointer input. -/
theorem hidden_sidebar_zero_offset (scale120 logicalW : Nat) (dx : Int) :
    webviewBlitOriginX scale120 false logicalW = 0 ∧
      paneLocalX scale120 false logicalW dx = dx := by
  simp [webviewBlitOriginX, paneLocalX, sidebarDevW]

/-- Integer scales (e.g. `120` = 1x, `240` = 2x) use `scale120 / 120` as WPE toplevel scale. -/
theorem wpeScale_integer (k : Nat) (hk : k > 0) :
    wpeScaleInt (120 * k) = k := by
  unfold wpeScaleInt
  have hne : (120 * k == 0) = false := by
    cases k with
    | zero => omega
    | succ n => simp
  simp [hne]

/-- Fractional `1.6x` scale (`scale120 = 192`, Hyprland `m2air`) keeps `wpeScale = 1` so device
    coordinates pass 1:1 to WebKit page zoom. -/
theorem wpeScale_fractional_1_6 : wpeScaleInt 192 = 1 := by
  decide

/-- Every press dispatches at the exact incoming cursor `(x, y)` — never relocated to `lastClick`. -/
theorem press_never_relocates (st : PointerState) (btn t : Nat) (x y dxTol dyTol : Int) (wpeCnt : Nat) :
    ∃ count, (onPress st btn t x y dxTol dyTol wpeCnt).2 = [.buttonDown x y count] := by
  unfold onPress
  exact ⟨_, rfl⟩

/-- Pointer motion never synthesizes a `buttonDown` or `buttonUp` event (preventing the WebKit
    `dragstart` text-drag trap). -/
theorem move_never_emits_synthetic_button (st : PointerState) (x y : Int) (wobbleTol : Nat) :
    ∀ ev ∈ (onMove st x y wobbleTol).2,
      match ev with
      | .move _ _ => True
      | .buttonDown _ _ _ => False
      | .buttonUp _ _ => False := by
  unfold onMove
  split
  · split
    · intro ev hev; simp at hev
    · intro ev hev
      simp at hev
      subst hev
      trivial
  · intro ev hev
    simp at hev
    subst hev
    trivial

/-- `onResize` always clears click history and active press state. -/
theorem resize_clears_click_history (st : PointerState) :
    (onResize st).lastClickMs = 0 ∧
      (onResize st).pressActive = false ∧
      (onResize st).pressDragging = false := by
  simp [onResize]

/-- Any press immediately after a resize is strictly single-click (`count = 1`) at the exact cursor. -/
theorem press_after_resize_is_single_click (st : PointerState) (btn t : Nat)
    (x y dxTol dyTol : Int) (wpeCnt : Nat) :
    (onPress (onResize st) btn t x y dxTol dyTol wpeCnt).2 = [.buttonDown x y 1] := by
  simp [onPress, onResize, isMultiClick]

/-- After dragging past the wobble threshold, release always lands at the exact cursor `(x, y)`. -/
theorem release_after_drag_at_cursor (st : PointerState) (x y : Int)
    (hdrag : st.pressDragging = true) :
    (onRelease st 1 x y).2 = [.buttonUp x y] := by
  simp [onRelease, hdrag]

/-! ## Mutant Refutation (Pre-Fix Relocating Press) -/

/-- Mutant reproducing the pre-fix `host_input.c:316-321` bug: relocates a qualifying second press
    onto `(st.lastClickX, st.lastClickY)`. -/
def mutantRelocatingOnPress (st : PointerState) (btn t : Nat) (x y dxTol dyTol : Int) (wpeCnt : Nat) :
    PointerState × List DispatchedEvent :=
  let multi := isMultiClick st btn t x y dxTol dyTol
  let (px, py) := if multi then (st.lastClickX, st.lastClickY) else (x, y)
  let count := if multi then (if wpeCnt > 1 then wpeCnt else 2) else 1
  ({ st with lastClickX := px, lastClickY := py, lastClickBtn := btn, lastClickMs := t },
   [.buttonDown px py count])

/-- The pre-fix relocating mutant violates cursor fidelity on the `1.6x` witness reproduced on
    WPE WebKit 2.54.4 (`qa` at `1827`, `qb` at `1839` = `7.5 CSS px` away, `150 ms` later). -/
theorem mutant_relocating_press_violates_cursor_fidelity :
    let st : PointerState := { lastClickX := 1827, lastClickY := 82, lastClickMs := 1000, lastClickBtn := 1 }
    ∀ count, (mutantRelocatingOnPress st 1 1150 1839 82 13 8 1).2 ≠ [.buttonDown 1839 82 count] := by
  intro st count h
  have hm : (mutantRelocatingOnPress st 1 1150 1839 82 13 8 1).2 = [.buttonDown 1827 82 2] := by
    decide
  rw [hm] at h
  injection h with h1
  injection h1 with hx _ _
  omega

end LeanUI.Spec.PointerInputSpec
