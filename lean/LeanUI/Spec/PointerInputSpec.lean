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
  let scale := if scale120 == 0 then 120 else scale120
  if visible then (logicalW * scale + 60) / 120 else 0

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
    let st : PointerState :=
      { lastClickX := 1827, lastClickY := 82, lastClickMs := 1000, lastClickBtn := 1 }
    ∀ count, (mutantRelocatingOnPress st 1 1150 1839 82 13 8 1).2 ≠ [.buttonDown 1839 82 count] := by
  intro st count h
  have hm : (mutantRelocatingOnPress st 1 1150 1839 82 13 8 1).2 = [.buttonDown 1827 82 2] := by
    decide
  rw [hm] at h
  injection h with h1
  injection h1 with hx _ _
  omega

/-! ## Wave 1 Hardened Pointer State Machine (Zero Deadzone, Exact Modifiers, Distance-Aware Count)

Addresses Live Bug L7 and Quorum P0 findings Q-A, Q-B, and Q-C in `webview-host/host_input.c`:
- **Zero drag deadzone & zero release snap-back (L7)**: every real `ORB_WV_IN_MOVE` forwards
  immediately and `ORB_WV_IN_BUTTON` (up) releases at the exact cursor `(x, y)` so narrow `3..4 px`
  1-character selections (`'i'`, `'.'`, `'('` at `1.6x`) never collapse to 0 characters.
- **Button modifier bitmask updated before event construction (Q-A & Q-C)**: `pointerButtons` adds
  `bbit` *before* building `buttonDown` modifiers, clears `bbit` *before* building `buttonUp`
  modifiers, and clears `pointerButtons := 0` on `onResizeV2`.
- **Host-owned spatial+temporal `clickCount` (Q-B)**: replaces `wpe_view_compute_press_count`
  (which ignored distance in `WPEView.cpp:1045-1060` and emitted false `count = 3` paragraph
  triple-clicks on `A -> distant B -> near B`). -/

/-- Dispatched WPE pointer event carrying explicit `WPEModifiers` bitmask (`UInt32`). -/
inductive DispatchedEventV2 where
  | move (x y : Int) (mods : UInt32)
  | buttonDown (x y : Int) (count : Nat) (mods : UInt32)
  | buttonUp (x y : Int) (mods : UInt32)
  deriving DecidableEq, Repr

/-- Hardened pointer state tracking host-owned `clickCount` and held `pointerButtons` mask. -/
structure PointerStateV2 where
  lastClickX : Int := 0
  lastClickY : Int := 0
  lastClickMs : Nat := 0
  lastClickBtn : Nat := 0
  clickCount : Nat := 0
  pointerButtons : UInt32 := 0
  deriving DecidableEq, Repr

/-- Map WPE button number (`1 = primary, 2 = middle, 3 = secondary`) to its modifier bit. -/
def buttonModBit : Nat → UInt32
  | 1 => 256
  | 2 => 512
  | 3 => 1024
  | _ => 0

/-- Resize/scale reset clears both multi-click history AND held button modifiers (fixing Q-C). -/
def onResizeV2 (st : PointerStateV2) : PointerStateV2 :=
  { st with lastClickMs := 0, lastClickBtn := 0, clickCount := 0, pointerButtons := 0 }

/-- Spatial + temporal multi-click test (`<= 420 ms`, `|dx| <= dxTol`, `|dy| <= dyTol`). -/
def isMultiClickV2 (st : PointerStateV2) (btn t : Nat) (x y dxTol dyTol : Int) : Bool :=
  st.lastClickBtn == btn &&
  st.clickCount > 0 &&
  t ≥ st.lastClickMs &&
  t - st.lastClickMs ≤ 420 &&
  Int.natAbs (x - st.lastClickX) ≤ dxTol.toNat &&
  Int.natAbs (y - st.lastClickY) ≤ dyTol.toNat

/-- Hardened `ORB_WV_IN_BUTTON` (down): updates `pointerButtons` BEFORE building `evMods` (Q-A)
    and increments host-owned `clickCount` iff spatially & temporally within `isMultiClickV2` (Q-B). -/
def onPressV2 (st : PointerStateV2) (btn t : Nat) (kbMods : UInt32) (x y dxTol dyTol : Int) :
    PointerStateV2 × List DispatchedEventV2 :=
  let multi := isMultiClickV2 st btn t x y dxTol dyTol
  let count := if multi then st.clickCount + 1 else 1
  let nextBtns := st.pointerButtons ||| buttonModBit btn
  let evMods := kbMods ||| nextBtns
  let st' : PointerStateV2 :=
    { lastClickX := x
      lastClickY := y
      lastClickMs := t
      lastClickBtn := btn
      clickCount := count
      pointerButtons := nextBtns }
  (st', [.buttonDown x y count evMods])

/-- Hardened `ORB_WV_IN_MOVE`: forwards every move without a `2.5 * page_zoom` deadzone (L7) and
    cancels multi-click chaining once the pointer moves past `dragResetTol` while a button is down. -/
def onMoveV2 (st : PointerStateV2) (kbMods : UInt32) (x y : Int) (dragResetTol : Nat := 4) :
    PointerStateV2 × List DispatchedEventV2 :=
  let movedFar :=
    st.pointerButtons != 0 &&
      (Int.natAbs (x - st.lastClickX) > dragResetTol ||
       Int.natAbs (y - st.lastClickY) > dragResetTol)
  let st' := if movedFar then { st with clickCount := 0 } else st
  (st', [.move x y (kbMods ||| st.pointerButtons)])

/-- Hardened `ORB_WV_IN_BUTTON` (up): clears `bbit` BEFORE building `evMods` (Q-A) and always
    releases at the exact cursor `(x, y)` without snapping back to `pressX` (L7). -/
def onReleaseV2 (st : PointerStateV2) (btn : Nat) (kbMods : UInt32) (x y : Int) :
    PointerStateV2 × List DispatchedEventV2 :=
  let nextBtns := st.pointerButtons &&& (~~~(buttonModBit btn))
  let evMods := kbMods ||| nextBtns
  ({ st with pointerButtons := nextBtns }, [.buttonUp x y evMods])

/-- Zero-deadzone drag fidelity: any press-move-release sequence — including a `3 dev px` drag
    across a narrow `'i'` glyph at `1.6x` — delivers all three events at their exact coordinates. -/
theorem narrow_glyph_drag_preserved_exact
    (st : PointerStateV2) (t : Nat) (kbMods : UInt32) (x0 y0 x1 y1 dxTol dyTol : Int) :
    let (s1, e1) := onPressV2 st 1 t kbMods x0 y0 dxTol dyTol
    let (s2, e2) := onMoveV2 s1 kbMods x1 y1
    let (_, e3)  := onReleaseV2 s2 1 kbMods x1 y1
    (∃ c m1, e1 = [.buttonDown x0 y0 c m1]) ∧
      (∃ m2, e2 = [.move x1 y1 m2]) ∧
      (∃ m3, e3 = [.buttonUp x1 y1 m3]) := by
  dsimp [onPressV2, onMoveV2, onReleaseV2]
  exact ⟨⟨_, _, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Button modifier ordering (Q-A) and resize cleanup (Q-C): primary `buttonDown` includes bit `256`,
    matching `buttonUp` clears bit `256`, and `onResizeV2` clears all held button bits. -/
theorem button_modifiers_consistent_on_down_up_and_resize
    (t : Nat) (x y dxTol dyTol : Int) :
    let (sDown, eDown) := onPressV2 {} 1 t 0 x y dxTol dyTol
    let (sUp, eUp) := onReleaseV2 sDown 1 0 x y
    eDown = [.buttonDown x y 1 256] ∧
      eUp = [.buttonUp x y 0] ∧
      sUp.pointerButtons = 0 ∧
      (onResizeV2 sDown).pointerButtons = 0 := by
  unfold onPressV2 onReleaseV2 onResizeV2 isMultiClickV2 buttonModBit
  simp

/-- Distance-aware click sequencing (Q-B): rapid clicks at `A (100, 80)` -> distant `B (900, 80)` ->
    near `B (902, 80)` produce counts `(1, 1, 2)` (word double-click at `B`), never a false `3`. -/
theorem distant_click_resets_sequence_to_double_not_triple :
    let (s1, e1) := onPressV2 {} 1 1000 0 100 80 13 8
    let (s2, e2) := onPressV2 s1 1 1120 0 900 80 13 8
    let (_,  e3) := onPressV2 s2 1 1240 0 902 80 13 8
    e1 = [.buttonDown 100 80 1 256] ∧
      e2 = [.buttonDown 900 80 1 256] ∧
      e3 = [.buttonDown 902 80 2 256] := by
  decide

/-- Bug L7 Refutation: the pre-fix `onMove` (`wobbleTol = 4` at `1.6x`) + `onRelease` snap-back
    drops the `3 dev px` move from `100` to `103` (`[]`) and snaps `buttonUp` back to `100`,
    collapsing a 1-character `'i'` selection to zero width! -/
theorem mutant_deadzone_collapses_narrow_glyph_selection :
    let (s1, _) := onPress {} 1 1000 100 80 13 8 1
    let (s2, mEvs) := onMove s1 103 80 4
    let (_, uEvs) := onRelease s2 1 103 80
    mEvs = [] ∧ uEvs = [.buttonUp 100 80] := by
  decide

/-! ## Cross-Process Button Conservation & Drag-Scroll Selection Extension

Models two cross-process `host_input.c` ↔ `WebKit::EventHandler` invariants:
1. **Button-release conservation across focus loss & resize**: clearing `pointerButtons` in the host
   without dispatching `WPE_EVENT_POINTER_UP` leaves WebKit's `EventHandler::m_mousePressed` true,
   causing phantom text selection on the next pointer move. `releaseHeldButtonsV2` emits one
   post-transition `buttonUp` per held button so host and WebKit button states always converge to `false`.
2. **Drag-selection extension across scripted scroll (`refresh_pointer_after_scroll`)**: when
   `__orbWpeScroll` finishes while `BUTTON1` (`256`) is held, re-dispatching `move` with `BUTTON1`
   preserved extends WebKit's active DOM `Selection` across the newly scrolled lines and clears
   multi-click chaining (`clickCount = 0`). -/

/-- WebKit's observed primary-button (`256`) pressed state after consuming a trace of WPE events. -/
def webkitPrimaryDownAfter (init : Bool) (evs : List DispatchedEventV2) : Bool :=
  evs.foldl (fun down ev =>
    match ev with
    | .buttonDown _ _ _ mods => down || ((mods &&& 256) != 0)
    | .buttonUp _ _ mods => (mods &&& 256) != 0
    | .move _ _ _ => down) init

/-- Emit `buttonUp` (with post-transition `evMods`, masking keyboard modifiers to `0x1f` as
    `host_input.c:327` does) for any held primary/middle/secondary buttons. -/
def releaseHeldButtonsV2 (st : PointerStateV2) (kbMods : UInt32) (px py : Int) :
    PointerStateV2 × List DispatchedEventV2 :=
  let km := kbMods &&& 0x1f
  let stepBtn (acc : UInt32 × List DispatchedEventV2) (bit : UInt32) :
      UInt32 × List DispatchedEventV2 :=
    if (acc.1 &&& bit) != 0 then
      let rem := acc.1 &&& (~~~bit)
      (rem, acc.2 ++ [.buttonUp px py (km ||| rem)])
    else
      acc
  let (rem1, ev1) := stepBtn (st.pointerButtons, []) 256
  let (rem2, ev2) := stepBtn (rem1, ev1) 512
  let (_, ev3) := stepBtn (rem2, ev2) 1024
  ({ st with pointerButtons := 0, clickCount := 0 }, ev3)

/-- Focus-out (`ORB_WV_IN_FOCUS(0)`) releases held buttons in WebKit before clearing pointer state. -/
def onFocusOutV2 (st : PointerStateV2) (kbMods : UInt32) (px py : Int) :
    PointerStateV2 × List DispatchedEventV2 :=
  releaseHeldButtonsV2 st kbMods px py

/-- Scripted scroll completion (`on_scroll_done` → `refresh_pointer_after_scroll`):
    refreshes `:hover` when `pointerButtons == 0` and extends active primary drag selection
    when `BUTTON1` (`256`) is held, while ignoring non-primary-only holds. -/
def onScrollSettledV2 (st : PointerStateV2) (pointerKnown : Bool) (kbMods : UInt32) (px py : Int) :
    PointerStateV2 × List DispatchedEventV2 :=
  let km := kbMods &&& 0x1f
  if !pointerKnown then
    (st, [])
  else if st.pointerButtons == 0 then
    (st, [.move px py km])
  else if (st.pointerButtons &&& 256) != 0 then
    ({ st with clickCount := 0 }, [.move px py (km ||| st.pointerButtons)])
  else
    (st, [])

/-- Focus loss after a primary press emits `buttonUp` and converges both host `pointerButtons`
    and WebKit's observed primary-down state to unpressed (`false`). -/
theorem focus_out_conserves_primary_release
    (t : Nat) (x y dxTol dyTol : Int) :
    let (sDown, eDown) := onPressV2 {} 1 t 0 x y dxTol dyTol
    let (sOut, eOut) := onFocusOutV2 sDown 0 x y
    sOut.pointerButtons = 0 ∧
      eOut = [.buttonUp x y 0] ∧
      webkitPrimaryDownAfter false (eDown ++ eOut) = false := by
  unfold onPressV2 onFocusOutV2 releaseHeldButtonsV2 isMultiClickV2 buttonModBit webkitPrimaryDownAfter
  simp

/-- Pre-fix focus-loss mutant (`host_input.c:529` before fix): zeroes `pointerButtons` silently
    without dispatching `WPE_EVENT_POINTER_UP`, leaving WebKit's primary-down state wedged `true`. -/
def mutantSilentFocusOutV2 (st : PointerStateV2) : PointerStateV2 × List DispatchedEventV2 :=
  ({ st with pointerButtons := 0, clickCount := 0 }, [])

theorem mutant_silent_focus_clear_wedges_webkit_primary :
    let (sDown, eDown) := onPressV2 {} 1 1000 0 240 160 13 8
    let (sMut, eMut) := mutantSilentFocusOutV2 sDown
    sMut.pointerButtons = 0 ∧
      webkitPrimaryDownAfter false (eDown ++ eMut) = true := by
  decide

/-- Scripted scroll completion during a held primary press dispatches a drag `move` carrying
    `WPE_MODIFIER_POINTER_BUTTON1` (`256`) and resets `clickCount` to `0`, whereas an unpressed
    scroll completion dispatches a hover-only `move` (`0`). -/
theorem scroll_settled_extends_primary_drag_and_preserves_hover
    (t : Nat) (x y dxTol dyTol : Int) :
    let (sDown, _) := onPressV2 {} 1 t 0 x y dxTol dyTol
    let (sDrag, eDrag) := onScrollSettledV2 sDown true 0 x y
    let (_, eHover) := onScrollSettledV2 {} true 0 x y
    sDrag.clickCount = 0 ∧
      eDrag = [.move x y 256] ∧
      eHover = [.move x y 0] := by
  unfold onPressV2 onScrollSettledV2 isMultiClickV2 buttonModBit
  simp

end LeanUI.Spec.PointerInputSpec
