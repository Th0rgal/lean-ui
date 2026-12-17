import LeanUI.Kernel
import LeanUI.Scene
import LeanUI.WebView.Session
import LeanUI.Widgets.Composer
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.CommandPalette
import LeanUI.Spec.CommandPaletteLruCoalesceSpec
/-!
# WebViewRecoveryWindowStopsSpec — WebView Recovery/Autoscroll, Shared `ImeCaret`, Windowed `O(N)` Stops & Auto-Hide Scrollbar

## Human Spec Card
- **Target**:
  - `lean/LeanUI/WebView/Session.lean` (`HybridInputSession.onScaleChange`, `webPrimaryDragActive`,
    `buttonsToReleaseOnLeave`, `hoverReplayPointDev?`, `visibleSelectionRange`, `autoscrollDelta`,
    `clampSelectionY`, `onLayoutWhileSelecting`, `onScrollWhileSelecting`, `WebViewRecoveryState.toPlan`,
    `WebViewRecoveryState.onHostDisconnect`)
  - `lean/LeanUI/Kernel.lean` & `lean/LeanUI/Scene.lean` (`ImeCaret.shouldHide`, `ImeCaret.fromBytes`,
    `ImeCaret.offset`, `ImeCaret.splitPreedit`, `ImeCaret.fromRawPreedit`, `TextCaretSpec.hideBar`,
    `emitTextSelection`, `emitTextCaret`)
  - `lean/LeanUI/Kit/SidebarTree.lean` (`InlineRenameState.stopsFromShapedRunsWindowed`,
    `InlineRenameState.clickAtShapedRuns`, `InlineRenameState.setPreeditWithCaret`)
  - `lean/LeanUI/Kit/CommandPalette.lean` (`paletteMaxVisibleRows`, `PaletteState.onKey`,
    `PaletteState.clickAtShapedRuns`, `PaletteState.setPreeditWithCaret`)
  - `lean/LeanUI/Widgets/Composer.lean` (`ComposerBuffer.editorCaretPos`,
    `ComposerBuffer.preeditCursorFromUtf8Bytes`, `ComposerBuffer.editCompositionEvent`,
    `ComposerScrollbarState`)
- **Guarantees**:
  1. **Multi-DPI Grab Hygiene, Leave Conservation & Overlay-Clipped Selection Autoscroll (`W11-1` & `Orb #2852–#2885`)**:
     `HybridInputSession.onScaleChange` preserves `grab` when normalized `scale120` is unchanged and clears
     `grab = none, held = []` on any effective DPI transition; `buttonsToReleaseOnLeave` emits held buttons
     exclusively for `.webStage` grabs; `hoverReplayPointDev?` suppresses replay outside the window, under modals,
     or on the native divider while replaying both idle `.webStage` hover and active `0x110` `webPrimaryDragActive`
     drags; `autoscrollDelta` stays bounded by `[-maxStep, maxStep]` and never inverts direction on short viewports;
     and `onScrollWhileSelecting` preserves `pinned = true` across content shrink while unpinning upward selection.
  2. **Bounded Zero-Data-Loss `WebViewRecoveryState` Crash Respawn (`W11-1`)**:
     `onHostDisconnect` unconditionally clears `inp.grab`, `inp.held`, and `inp.webFocused`, suppresses duplicate
     or over-budget (`respawnCount ≥ maxRespawns`) fork loops, and emits a positive-dimension `[1, 65535]` /
     `[1, 1200]` `WebViewRecoveryPlan` preserving active URL/HTML, subpixel scroll offsets, and unsaved drafts.
  3. **Shared `ImeCaret` Interior UTF-8 Byte Mapping, Raw Normalization & `hideBar` Selection Preservation (`Orb #2843`)**:
     `ImeCaret.fromBytes` sets `hidden = true` iff `!text.isEmpty ∧ cb < 0 ∧ ce < 0`, bounds `offset ≤ text.length`,
     reconstructs `before ++ after = text`, maps raw Wayland UTF-8 byte offsets accurately across `\t`/`\r\n`/C0
     normalization (`ImeCaret.fromRawPreedit`), bounds `ComposerBuffer.editorCaretPos`, and suppresses only the caret
     bar (`emitTextCaret = []`) while keeping `emitTextSelection` intact when `hideBar = true`.
  4. **Windowed `O(N)` Bitmap Shaped Stops, `CommandPalette` Paging & Auto-Hiding `ComposerScrollbarState` (`W11-2/3`)**:
     `stopsFromShapedRunsWindowed` skips both pre-window (`< loBnd`) and post-window (`≥ cap`) glyphs without charging
     offscreen `xAdvance`; `PaletteState.clickAtShapedRuns` lands on a UAX #29 grapheme boundary in `[0, query.length]`;
     `paletteMaxVisibleRows` stays in `[1, 9]`; and `ComposerScrollbarState` stays quiescent on `dySub = 0`, excludes
     negative `relXPx < 0` and sticky touch hover, resets drag on window blur, and expands `5px -> 8px` on drag/gutter.
- **Two-Sided Mutant Witnesses**:
  - `mutant_w11_1_unreleased_dpi_grab_and_unbounded_respawn_loop`
  - `mutant_w11_2_unwindowed_shaped_stops_shift_scrolled_click_by_154px`
  - `mutant_w11_3_palette_pgdn_jumps_to_end_and_sticky_touch_scrollbar`
  - `mutant_w11_4_ignored_hidden_ime_caret_and_unclipped_dock_autoscroll`
-/
namespace LeanUI.Spec

open LeanUI
open LeanUI.WebView
open LeanUI.Widgets
open LeanUI.Kit.SidebarTree
open LeanUI.Kit.CommandPalette

/-! ## 1. Multi-DPI Grab Hygiene, Leave Conservation, Overlay Autoscroll & Crash Recovery (`W11-1`) -/

theorem onScaleChange_hygiene (s : HybridInputSession) (newScale120 : Nat) :
    let sc := if newScale120 == 0 then 120 else newScale120
    (s.activeScale120 = 0 →
      s.onScaleChange newScale120 = ({ s with activeScale120 := sc }, false)) ∧
    (s.activeScale120 ≠ 0 ∧ sc = s.activeScale120 →
      s.onScaleChange newScale120 = (s, false)) ∧
    (s.activeScale120 ≠ 0 ∧ sc ≠ s.activeScale120 →
      (s.onScaleChange newScale120).1.grab = none ∧
      (s.onScaleChange newScale120).1.held = [] ∧
      (s.onScaleChange newScale120).1.activeScale120 = sc ∧
      (s.onScaleChange newScale120).2 = (s.grab == some .webStage)) := by
  intro sc
  unfold HybridInputSession.onScaleChange
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    simp [hz, sc]
  · intro ⟨hnz, heq⟩
    have heq' : (if newScale120 = 0 then 120 else newScale120) = s.activeScale120 := by
      simpa [sc] using heq
    simp [hnz, heq']
  · intro ⟨hnz, hne⟩
    have hne' : (if newScale120 = 0 then 120 else newScale120) ≠ s.activeScale120 := by
      simpa [sc] using hne
    simp [hnz, hne', sc]

theorem buttonsToReleaseOnLeave_excludes_native_panes (s : HybridInputSession)
    (hnotWeb : s.grab ≠ some .webStage) :
    s.buttonsToReleaseOnLeave = [] := by
  unfold HybridInputSession.buttonsToReleaseOnLeave
  have hneq : (s.grab == some .webStage) = false := beq_false_of_ne hnotWeb
  simp [hneq]

theorem buttonsToReleaseOnLeave_emits_web_held (s : HybridInputSession)
    (hweb : s.grab = some .webStage) :
    s.buttonsToReleaseOnLeave = s.held := by
  unfold HybridInputSession.buttonsToReleaseOnLeave
  simp [hweb]

theorem hoverReplayPointDev_exact_characterization (s : HybridInputSession)
    (devW scale120 sidebarLogicalW : Nat) (sidebarVisible pointerInside modalOpen : Bool) :
    let pt := HybridInputSession.toWebStagePointDev devW scale120 sidebarVisible sidebarLogicalW s.lastSubX s.lastSubY
    let onWeb := HybridInputSession.classifyTarget devW scale120 sidebarVisible sidebarLogicalW s.lastSubX == .webStage
    ((pointerInside = false ∨ modalOpen = true) →
      s.hoverReplayPointDev? devW scale120 sidebarVisible sidebarLogicalW pointerInside modalOpen = none) ∧
    ((pointerInside = true ∧ modalOpen = false ∧ (s.webPrimaryDragActive = true ∨ (s.grab = none ∧ onWeb = true))) →
      s.hoverReplayPointDev? devW scale120 sidebarVisible sidebarLogicalW pointerInside modalOpen = some pt) ∧
    ((pointerInside = true ∧ modalOpen = false ∧ s.webPrimaryDragActive = false ∧ onWeb = false) →
      s.hoverReplayPointDev? devW scale120 sidebarVisible sidebarLogicalW pointerInside modalOpen = none) := by
  intro pt onWeb
  unfold HybridInputSession.hoverReplayPointDev?
  refine ⟨?_, ?_, ?_⟩
  · intro hsup
    rcases hsup with hout | hmod
    · simp [hout]
    · simp [hmod]
  · intro ⟨hin, hmod, hact⟩
    rcases hact with hdrag | ⟨hng, hweb⟩
    · simp [hin, hmod, hdrag, pt]
    · simp [hin, hmod, hng, onWeb] at hweb ⊢
      simp [hweb, pt]
  · intro ⟨hin, hmod, hndrag, hnoweb⟩
    simp [hin, hmod, hndrag, onWeb] at hnoweb ⊢
    simp [hnoweb]

theorem dock_overlay_clamps_selection_and_autoscrolls_down
    (scrollerTop scrollerBottom dockTop pointerY : Int)
    (hdock : scrollerTop + 120 ≤ dockTop)
    (hfit : dockTop ≤ scrollerBottom)
    (hptr : dockTop ≤ pointerY) :
    let (vTop, vBot) := visibleSelectionRange scrollerTop scrollerBottom (some dockTop)
    clampSelectionY pointerY vTop vBot < dockTop ∧
      autoscrollDelta pointerY vTop vBot 36 18 > 0 := by
  dsimp [visibleSelectionRange, clampSelectionY, autoscrollDelta]
  have hgt16 : dockTop > scrollerTop + 16 := by omega
  have hmin : min scrollerBottom dockTop = dockTop := by omega
  have heff : min (36 : Int) ((dockTop - scrollerTop) / 2) = 36 := by omega
  have hnotle : ¬ (dockTop ≤ scrollerTop + 16) := by omega
  have hnot36 : ¬ ((36 : Int) ≤ 0) := by omega
  have hnot18 : ¬ ((18 : Int) ≤ 0) := by omega
  have hnottop : ¬ (pointerY < scrollerTop + 36) := by omega
  have hbot : pointerY > dockTop - 36 := by omega
  simp [hgt16, hmin, heff, hnotle, hnot36, hnot18, hnottop, hbot]
  omega

theorem autoscrollDelta_deadzone_eq_zero (pointerY top bottom zone maxStep : Int)
    (hlo : top + min zone ((bottom - top) / 2) ≤ pointerY)
    (hhi : pointerY ≤ bottom - min zone ((bottom - top) / 2)) :
    autoscrollDelta pointerY top bottom zone maxStep = 0 := by
  unfold autoscrollDelta
  dsimp only
  by_cases hg : (bottom ≤ top + 16 || min zone ((bottom - top) / 2) ≤ 0 || maxStep ≤ 0) = true
  · simp [hg]
  · have hnt : ¬ (pointerY < top + min zone ((bottom - top) / 2)) := by omega
    have hnb : ¬ (pointerY > bottom - min zone ((bottom - top) / 2)) := by omega
    simp [hg, hnt, hnb]

theorem autoscrollDelta_natAbs_le_maxStep (pointerY top bottom zone : Int) (maxStep : Nat) :
    (autoscrollDelta pointerY top bottom zone (Int.ofNat maxStep)).natAbs ≤ maxStep := by
  unfold autoscrollDelta
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  by_cases hg : (bottom ≤ top + 16 || min zone ((bottom - top) / 2) ≤ 0 || (maxStep : Int) ≤ 0) = true
  · simp only [hg, ↓reduceIte]
    omega
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    by_cases htop : pointerY < top + min zone ((bottom - top) / 2)
    · simp only [htop, ↓reduceIte]
      omega
    · simp only [htop, ↓reduceIte]
      by_cases hbot : pointerY > bottom - min zone ((bottom - top) / 2)
      · simp only [hbot, ↓reduceIte]
        omega
      · simp only [hbot, ↓reduceIte]
        omega

theorem onLayoutWhileSelecting_dichotomy (s : SelectionScrollState) (newHeight client : Nat) :
    onLayoutWhileSelecting s true newHeight client = s ∧
    (s.pinned = true →
      onLayoutWhileSelecting s false newHeight client = { pinned := true, top := newHeight - client }) := by
  unfold onLayoutWhileSelecting
  constructor
  · rfl
  · intro hp
    simp [hp]

theorem onScrollWhileSelecting_shrink_preserves_pin (s : SelectionScrollState) (intent : Bool)
    (height client newTop nearPx : Nat) (hpin : s.pinned = true)
    (hatBot : height - client ≤ newTop) :
    (onScrollWhileSelecting s intent false height client newTop nearPx) =
      { pinned := true, top := height - client } := by
  unfold onScrollWhileSelecting
  dsimp only
  have ht : min newTop (height - client) = height - client := Nat.min_eq_right hatBot
  cases intent
  · simp [ht, hpin]
  · simp [ht, hpin]
    exact Nat.min_le_right _ _

theorem upward_selection_autoscroll_unpins_without_bottom_snap :
    onScrollWhileSelecting { pinned := true, top := 600 } false true 1000 400 590 24 =
      { pinned := false, top := 590 } := by
  decide

theorem webViewRecoveryPlan_dims_and_scale_bounded (st : WebViewRecoveryState) :
    1 ≤ st.toPlan.widthDev.toNat ∧ st.toPlan.widthDev.toNat ≤ 65535 ∧
    1 ≤ st.toPlan.heightDev.toNat ∧ st.toPlan.heightDev.toNat ≤ 65535 ∧
    1 ≤ st.toPlan.scale120.toNat ∧ st.toPlan.scale120.toNat ≤ 1200 := by
  unfold WebViewRecoveryState.toPlan clampWebViewDimU32 clampWebViewScale120U32
  dsimp only
  by_cases h0 : st.scale120 = 0
  · simp [h0]
    omega
  · have hb : (st.scale120 == 0) = false := beq_false_of_ne h0
    simp [hb]
    omega

theorem onHostDisconnect_hygiene_and_budget (st : WebViewRecoveryState) (inp : HybridInputSession) :
    let (st', inp', plan?) := st.onHostDisconnect inp
    inp'.grab = none ∧
    inp'.held = [] ∧
    inp'.webFocused = false ∧
    st'.hostAlive = false ∧
    (((st.hostAlive = false ∧ st.respawnPending = true) ∨ st.respawnCount ≥ st.maxRespawns) →
      plan? = none ∧ st'.respawnCount = st.respawnCount) ∧
    (((st.hostAlive = true ∨ st.respawnPending = false) ∧ st.respawnCount < st.maxRespawns) →
      plan? = some st.toPlan ∧ st'.respawnCount = st.respawnCount + 1 ∧
      st'.respawnPending = true) := by
  unfold WebViewRecoveryState.onHostDisconnect
  dsimp only
  cases hcond : ((!st.hostAlive && st.respawnPending) || decide (st.respawnCount ≥ st.maxRespawns))
  · refine ⟨rfl, rfl, rfl, rfl, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    intro hbad
    rcases hbad with ⟨hdead, hpend⟩ | hge
    · simp [hdead, hpend] at hcond
    · simp [hge] at hcond
  · refine ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro ⟨hready, hlt⟩
    rcases hready with halive | hnpend
    · simp [halive, Nat.not_le_of_lt hlt] at hcond
    · simp [hnpend, Nat.not_le_of_lt hlt] at hcond

theorem recovery_navigation_retry_and_loop_bounds (st : WebViewRecoveryState) (uri html : String) :
    (st.recordLoadURL uri).draftPayload = none ∧
    (st.recordLoadURL uri).respawnCount = 0 ∧
    (st.recordLoadHTML html).draftPayload = none ∧
    (st.markRespawned false).respawnPending = false ∧
    (st.markRespawned false).hostAlive = false ∧
    st.onHealthyFrame.hostAlive = true ∧
    st.onHealthyFrame.respawnPending = false ∧
    st.onHealthyFrame.respawnCount = st.respawnCount := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Shared `ImeCaret`, Raw UTF-8 Normalization & `hideBar` Selection Preservation (`Orb #2843`) -/

theorem imeCaret_fromBytes_hidden_iff (text : String) (cb ce : Int) :
    (ImeCaret.fromBytes text cb ce).hidden = true ↔
      (text.isEmpty = false ∧ cb < 0 ∧ ce < 0) := by
  unfold ImeCaret.fromBytes ImeCaret.shouldHide
  by_cases he : text.isEmpty = true
  · simp [he]
  · have hef : text.isEmpty = false := Bool.eq_false_iff.mpr he
    by_cases hcb : cb < 0
    · by_cases hce : ce < 0
      · simp [hef, hcb, hce]
      · simp [hef, hcb, hce]
    · simp [hef, hcb]

theorem imeCaret_offset_le_length (caret : ImeCaret) (text : String) :
    caret.offset text ≤ text.length := by
  unfold ImeCaret.offset
  exact Nat.min_le_left _ _

theorem imeCaret_splitPreedit_reconstructs (caret : ImeCaret) (text : String) :
    let (before, after) := caret.splitPreedit text
    before ++ after = text := by
  dsimp [ImeCaret.splitPreedit]
  rw [String.ext_iff]
  simp [String.toList_append, List.take_append_drop]

theorem editorCaretPos_in_display_bounds (buf : ComposerBuffer) :
    buf.editorCaretPos ≤ buf.text.length + buf.imePreeditText.length := by
  unfold ComposerBuffer.editorCaretPos ComposerBuffer.clampCursor
  dsimp only
  have h1 : min buf.cursorOffset buf.text.length ≤ buf.text.length := Nat.min_le_right _ _
  have h2 : min buf.imePreeditText.length (buf.imeCursorScalar.getD buf.imePreeditText.length) ≤
      buf.imePreeditText.length := Nat.min_le_left _ _
  omega

theorem imeCaret_fromRawPreedit_bounds (normalize : String → String) (raw : String) (cb ce : Int) :
    let (norm, caret) := ImeCaret.fromRawPreedit normalize raw cb ce
    norm = normalize raw ∧
    caret.offset norm ≤ norm.length ∧
    (normalize raw = "" → caret = {}) := by
  unfold ImeCaret.fromRawPreedit
  by_cases he : (normalize raw).isEmpty = true
  · have hnil : normalize raw = "" := String.isEmpty_iff.mp he
    simp [hnil, ImeCaret.offset]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hne : normalize raw ≠ "" := fun h => he (String.isEmpty_iff.mpr h)
    by_cases hh : (ImeCaret.fromBytes raw cb ce).hidden = true
    · simp [hh, hne, ImeCaret.offset]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]
      cases (ImeCaret.fromBytes raw cb ce).scalar with
      | none => simp [hne, ImeCaret.offset]
      | some rawOff => simp [hne, ImeCaret.offset, Nat.min_le_left]

theorem hideBar_preserves_selection_and_toggles_caret (scale120 : Nat)
    (box : ComputedBox) (lineH : SubPx) (c : TextCaretSpec) :
    emitTextSelection scale120 box (some { c with hideBar := true }) =
      emitTextSelection scale120 box (some c) ∧
    emitTextCaret scale120 { owner := some c.owner } box lineH (some { c with hideBar := true }) = [] ∧
    (emitTextCaret scale120 { owner := some c.owner } box lineH (some { c with hideBar := false })).length = 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold emitTextCaret
    simp
  · unfold emitTextCaret
    dsimp [FocusState.owner]
    by_cases h0 : c.length == 0
    · simp [h0]
    · simp [h0]

theorem imeCaret_raw_normalization_and_stale_reset_suite :
    ImeCaret.fromBytes "" (-1) (-1) = { scalar := none, hidden := false } ∧
    ImeCaret.fromBytes "にほん" (-1) (-1) = { scalar := none, hidden := true } ∧
    ImeCaret.fromBytes "にほん" 3 3 = { scalar := some 1, hidden := false } ∧
    (ImeCaret.fromBytes "にほん" 6 6).splitPreedit "にほん" = ("にほ", "ん") ∧
    (ComposerBuffer.editCompositionEvent {} (.preedit "\tab" 2 2)).1.imeCursorScalar = some 5 ∧
    (InlineRenameState.setPreeditWithCaret (InlineRenameState.start "r" "x") "\r\nab" 3 3).imeCaret.scalar = some 2 ∧
    (({ isOpen := true } : PaletteState).setPreeditWithCaret "\r\nab" 3 3).imeCaret.scalar = some 2 ∧
    (let b0 := (ComposerBuffer.editCompositionEvent {} (.preedit "にほん" 3 3)).1
     let b1 := b0.insertText "あ"
     let b2 := b1.setPreedit "にほんご"
     b2.editorCaretPos = 5) ∧
    (let bSel : ComposerBuffer := { text := "hello", selectionAnchor := some 0, cursorOffset := 5 }
     let (bPre, _) := bSel.editCompositionEvent (.imeBatch 0 0 "" "に" 3 3)
     bPre.text = "" ∧ bPre.selectionAnchor = none ∧ bPre.imePreeditText = "に") := by
  decide

/-! ## 3. Windowed `O(N)` Shaped Stops, `CommandPalette` Paging & `ComposerScrollbarState` (`W11-2/3`) -/

theorem palette_clickAtShapedRuns_bounds_and_grapheme (st : PaletteState) (relX : Int)
    (runs : List InlineRun) (winStart : Nat) (baseX : SubPx) (winEnd : Option Nat)
    (hopen : st.isOpen = true) :
    let st' := st.clickAtShapedRuns relX runs winStart baseX winEnd
    st'.selectedAll = false ∧
    st'.query = st.query ∧
    st'.effectiveCursor ≤ st'.query.length ∧
    isGraphemeBoundaryAt st'.query.toList.toArray st'.effectiveCursor = true := by
  intro st'
  have hsq : st'.selectedAll = false ∧ st'.query = st.query := by
    unfold st' PaletteState.clickAtShapedRuns
    simp only [hopen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hemp : st.query.toList.toArray.isEmpty = true
    · simp [hemp]
    · simp [hemp]
  rcases palette_effectiveCursor_bounded_and_grapheme_aligned st' with ⟨hle, hbnd⟩
  exact ⟨hsq.1, hsq.2, hle, hbnd⟩

theorem paletteMaxVisibleRows_in_bounds (vpHeightPx : Nat) :
    1 ≤ paletteMaxVisibleRows vpHeightPx ∧ paletteMaxVisibleRows vpHeightPx ≤ 9 := by
  unfold paletteMaxVisibleRows
  dsimp only
  omega

theorem composerScrollbar_zero_delta_quiescent (st : ComposerScrollbarState) (nowMs : Nat) :
    st.onScrollDelta 0 nowMs = st := by
  unfold ComposerScrollbarState.onScrollDelta
  simp

theorem composerScrollbar_touch_blur_and_negX_hygiene (st : ComposerScrollbarState) (boxW relX : Int) :
    (st.onPointerMove boxW relX true).pointerNearRight = false ∧
    (st.onPointerMove boxW relX true).gutterExpanded = false ∧
    (relX < 0 → (st.onPointerMove boxW relX false).pointerNearRight = false ∧
                (st.onPointerMove boxW relX false).gutterExpanded = false) ∧
    st.onWindowBlur.dragging = false ∧
    st.onWindowBlur.pointerNearRight = false ∧
    st.onWindowBlur.gutterExpanded = false := by
  refine ⟨by simp [ComposerScrollbarState.onPointerMove],
          by simp [ComposerScrollbarState.onPointerMove], ?_,
          by simp [ComposerScrollbarState.onWindowBlur],
          by simp [ComposerScrollbarState.onWindowBlur],
          by simp [ComposerScrollbarState.onWindowBlur]⟩
  intro hneg
  have hn : ¬ (0 ≤ relX) := by omega
  simp [ComposerScrollbarState.onPointerMove, hn]

theorem composerScrollbar_thumbWidth_cases (st : ComposerScrollbarState) :
    (st.dragging = false ∧ st.gutterExpanded = false → st.thumbWidthPx = 5) ∧
    ((st.dragging = true ∨ st.gutterExpanded = true) → st.thumbWidthPx = 8) := by
  unfold ComposerScrollbarState.thumbWidthPx
    composerScrollbarCompactWidthPx composerScrollbarExpandedWidthPx
  constructor
  · intro ⟨hd, hg⟩
    simp [hd, hg]
  · intro h
    rcases h with hd | hg
    · simp [hd]
    · simp [hg]

theorem composerScrollbar_hidden_without_overflow (st : ComposerScrollbarState) (nowMs : Nat) :
    st.isVisible false nowMs = false ∧ st.opacity false nowMs = 0 := by
  simp [ComposerScrollbarState.isVisible, ComposerScrollbarState.opacity]

private theorem bitmapTest_bitmapSet_self (seen : Array Bool) (s : Nat) (hs : s < seen.size) :
    InlineRenameState.bitmapTest (InlineRenameState.bitmapSet seen s) s = true := by
  unfold InlineRenameState.bitmapTest InlineRenameState.bitmapSet
  simp [hs]

private theorem bitmapTest_bitmapSet_mono (seen : Array Bool) (s t : Nat)
    (ht : InlineRenameState.bitmapTest seen t = true) :
    InlineRenameState.bitmapTest (InlineRenameState.bitmapSet seen s) t = true := by
  unfold InlineRenameState.bitmapTest at ht
  unfold InlineRenameState.bitmapTest InlineRenameState.bitmapSet
  by_cases hs : s < seen.size
  · simp only [hs, ↓reduceDIte, Array.size_set]
    by_cases hts : t < seen.size
    · simp only [hts, ↓reduceDIte] at ht ⊢
      by_cases heq : s = t
      · subst heq; simp
      · rw [Array.getElem_set_ne hs hts heq]; exact ht
    · simp [hts] at ht
  · simp only [hs, ↓reduceDIte]; exact ht

private theorem not_mem_dedupStopsBitmapAux_of_test (t : Nat) :
    ∀ (xs : List (Nat × SubPx)) (seen : Array Bool),
      InlineRenameState.bitmapTest seen t = true →
      t ∉ (InlineRenameState.dedupStopsBitmapAux seen xs).map Prod.fst
  | [], _, _ => by simp [InlineRenameState.dedupStopsBitmapAux]
  | (s, x) :: rest, seen, ht => by
    unfold InlineRenameState.dedupStopsBitmapAux
    by_cases hs : InlineRenameState.bitmapTest seen s = true
    · simp only [hs, ↓reduceIte]
      exact not_mem_dedupStopsBitmapAux_of_test t rest seen ht
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, not_or]
      refine ⟨?_, not_mem_dedupStopsBitmapAux_of_test t rest (InlineRenameState.bitmapSet seen s)
        (bitmapTest_bitmapSet_mono seen s t ht)⟩
      intro heq
      subst heq
      exact absurd ht (by simp [hs])

private theorem dedupStopsBitmapAux_nodup :
    ∀ (xs : List (Nat × SubPx)) (seen : Array Bool),
      (∀ p ∈ xs, p.1 < seen.size) →
      ((InlineRenameState.dedupStopsBitmapAux seen xs).map Prod.fst).Nodup
  | [], _, _ => by simp [InlineRenameState.dedupStopsBitmapAux]
  | (s, x) :: rest, seen, hlt => by
    unfold InlineRenameState.dedupStopsBitmapAux
    have hsLt : s < seen.size := hlt (s, x) (.head _)
    have hrest : ∀ p ∈ rest, p.1 < seen.size := fun p hp => hlt p (.tail _ hp)
    by_cases hs : InlineRenameState.bitmapTest seen s = true
    · simp only [hs, ↓reduceIte]
      exact dedupStopsBitmapAux_nodup rest seen hrest
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      have hsz : (InlineRenameState.bitmapSet seen s).size = seen.size := by
        unfold InlineRenameState.bitmapSet; simp [hsLt]
      refine ⟨not_mem_dedupStopsBitmapAux_of_test s rest (InlineRenameState.bitmapSet seen s)
        (bitmapTest_bitmapSet_self seen s hsLt),
        dedupStopsBitmapAux_nodup rest (InlineRenameState.bitmapSet seen s) (fun p hp => ?_)⟩
      rw [hsz]; exact hrest p hp

theorem dedupStopsBitmap_nodup_fst (cap : Nat) (rawStops : List (Nat × SubPx)) :
    ((InlineRenameState.dedupStopsBitmap cap rawStops).map Prod.fst).Nodup ∧
    InlineRenameState.dedupStopsBitmap cap [] = [] := by
  refine ⟨?_, by simp [InlineRenameState.dedupStopsBitmap, InlineRenameState.dedupStopsBitmapAux]⟩
  unfold InlineRenameState.dedupStopsBitmap
  dsimp only
  apply dedupStopsBitmapAux_nodup
  intro p hp
  simp only [List.mem_filter, decide_eq_true_eq] at hp
  simp only [Array.size_replicate]
  omega

theorem palette_pageUp_pageDown_in_bounds (st : PaletteState) (items : Array PaletteItem)
    (pageStep : Nat) (hopen : st.isOpen = true) (hpre : st.preedit = "") (hsz : 0 < items.size) :
    let (up, _, upCons) := st.onKey items 0xff55 0 false pageStep
    let (dn, _, dnCons) := st.onKey items 0xff56 0 false pageStep
    upCons = true ∧ dnCons = true ∧
    up.scrollRemainder = 0 ∧ dn.scrollRemainder = 0 ∧
    up.selectedIdx < items.size ∧ dn.selectedIdx < items.size := by
  have hne : (items.size == 0) = false := beq_false_of_ne (by omega)
  unfold PaletteState.onKey maskKeyMods
  simp [hopen, hpre, hne]
  omega

theorem windowed_shaped_stops_post_window_rtl_and_paging_suite :
    let mkG (cid advPx : Nat) : ShapedGlyph := { glyphId := cid + 10, cluster := cid, xAdvance := pxToSub advPx }
    let fullRun40 : InlineRun := {
      editorStart := some 0, scalarLen := some 40,
      glyphs := (List.range 40).map fun i => mkG i 7 }
    let irScroll : InlineRenameState := {
      rowId := "r", original := String.ofList (List.replicate 40 'a'),
      text := String.ofList (List.replicate 40 'a'), cursor := 39, selectAll := false }
    let irClicked := irScroll.clickAtShapedRuns 22 [fullRun40] 22 (pxToSub 16) (some 39)
    let rtlRun4 : InlineRun := { glyphs := [mkG 3 8, mkG 2 8, mkG 1 8, mkG 0 8] }
    let rtlStops4 := InlineRenameState.stopsFromShapedRunsWindowed #['א', 'ב', 'ג', 'ד'] 0 0 [rtlRun4] (some 2)
    let rtlRun3 : InlineRun := { glyphs := [mkG 2 8, mkG 1 8, mkG 0 8] }
    let rtlClickWin := (InlineRenameState.start "r" "אבג").clickAtShapedRuns 10 [rtlRun3] 0 0 (some 2)
    let rtlClickFull := (InlineRenameState.start "r" "אבג").clickAtShapedRuns 10 [rtlRun3] 0 0 none
    let ligGlyph : ShapedGlyph := { glyphId := 1, cluster := 0, xAdvance := pxToSub 21, innerStops := [1, 2] }
    let ligStops := InlineRenameState.stopsFromShapedRunsWindowed
      "ffix".toList.toArray 0 0 [{ glyphs := [ligGlyph, mkG 3 7] }] (some 2)
    let items30 : Array PaletteItem :=
      (List.replicate 30 ({ id := "it", title := "Item" } : PaletteItem)).toArray
    let palMid : PaletteState := { isOpen := true, selectedIdx := 15, scrollRemainder := 99 }
    let (palPgDn, _, _) := palMid.onKey items30 0xff9b 0 false 7
    let (palPgUp, _, _) := palMid.onKey items30 0xff9a 0 false 7
    irClicked.cursor = 22 ∧
    rtlStops4 = [(2, 0), (1, pxToSub 16), (0, pxToSub 24)] ∧
    rtlClickWin.cursor = 1 ∧
    rtlClickFull.cursor = 1 ∧
    ligStops = [(0, 0), (1, pxToSub 7), (2, pxToSub 14)] ∧
    palPgDn.selectedIdx = 22 ∧
    palPgDn.scrollRemainder = 0 ∧
    palPgUp.selectedIdx = 8 ∧
    palPgUp.scrollRemainder = 0 := by
  decide

/-! ## 4. Two-Sided Negative Mutant Witnesses -/

def buggyUnboundedDisconnect (st : WebViewRecoveryState) (inp : HybridInputSession) :
    WebViewRecoveryState × HybridInputSession × Option WebViewRecoveryPlan :=
  ({ st with respawnCount := st.respawnCount + 1 }, inp, some st.toPlan)

/-- Mutant W11-1: leaving `inp.grab` / `inp.held` set on DPI scale change or WPE host crash wedges
drag state, and omitting `hostAlive` / `maxRespawns` gating emits duplicate runaway respawns. -/
theorem mutant_w11_1_unreleased_dpi_grab_and_unbounded_respawn_loop :
    let inp : HybridInputSession := {
      grab := some .webStage, held := [0x110], webFocused := true, activeScale120 := 192 }
    let recAtCap : WebViewRecoveryState := { respawnCount := 5, maxRespawns := 5, hostAlive := true }
    let (_, badInp, badPlan) := buggyUnboundedDisconnect recAtCap inp
    let (_, goodInp, goodPlan) := recAtCap.onHostDisconnect inp
    let (dpiInp, released) := inp.onScaleChange 120
    badInp.grab = some .webStage ∧
    badPlan.isSome = true ∧
    goodInp.grab = none ∧
    goodInp.held = [] ∧
    goodPlan = none ∧
    dpiInp.grab = none ∧
    dpiInp.held = [] ∧
    released = true := by
  decide

/-- Mutant W11-2 (`W10-3-F2` before Wave 11): charging `xAdvance` for pre-window glyphs (`0..21`,
`22 * 7px = 154px`) shifts `stopsFromShapedRunsBidi` right by `154px`, causing a left-edge click at
`x = 22px` (`16px` ellipsis + `6px` pad) on a scrolled rename field (`winStart = 22`) to land at
`winStart` ONLY under `stopsFromShapedRunsWindowed` while landing far off under unwindowed stops. -/
theorem mutant_w11_2_unwindowed_shaped_stops_shift_scrolled_click_by_154px :
    let mkG (cid advPx : Nat) : ShapedGlyph := { glyphId := cid + 10, cluster := cid, xAdvance := pxToSub advPx }
    let fullRun40 : InlineRun := {
      editorStart := some 0, scalarLen := some 40,
      glyphs := (List.range 40).map fun i => mkG i 7 }
    let chars := (List.replicate 40 'a').toArray
    let oldStops := InlineRenameState.stopsFromShapedRunsBidi chars 22 (pxToSub 16) [fullRun40] (some 39)
    let newStops := InlineRenameState.stopsFromShapedRunsWindowed chars 22 (pxToSub 16) [fullRun40] (some 39)
    oldStops.find? (fun p => p.1 == 22) = some (22, pxToSub (16 + 22 * 7)) ∧
    newStops.find? (fun p => p.1 == 22) = some (22, pxToSub 16) := by
  decide

def buggyPalettePageDownEnd (count : Nat) : Nat :=
  if count == 0 then 0 else count - 1

/-- Mutant W11-3: pre-Wave-11 `PageDown` jumped straight to `count - 1` (`29`) instead of stepping by
`pageStep` (`15 + 9 = 24`), and calling `ComposerScrollbarState.onPointerMove` without `isTouch = true`
leaves sticky `gutterExpanded = true` hover state on touchscreens. -/
theorem mutant_w11_3_palette_pgdn_jumps_to_end_and_sticky_touch_scrollbar :
    let items30 : Array PaletteItem :=
      (List.replicate 30 ({ id := "it", title := "Item" } : PaletteItem)).toArray
    let pal : PaletteState := { isOpen := true, selectedIdx := 15 }
    let (curedPal, _, _) := pal.onKey items30 0xff56 0 false 9
    let badUntaggedTouch := ({} : ComposerScrollbarState).onPointerMove 500 490 false
    let curedTouch := ({} : ComposerScrollbarState).onPointerMove 500 490 true
    buggyPalettePageDownEnd 30 = 29 ∧
    curedPal.selectedIdx = 24 ∧
    badUntaggedTouch.gutterExpanded = true ∧
    curedTouch.gutterExpanded = false ∧
    curedTouch.pointerNearRight = false := by
  decide

def buggyAlwaysEndPreeditCaret (text : String) : ImeCaret :=
  { scalar := some text.length, hidden := false }

/-- Mutant W11-4 (`Orb #2843/#2861`): ignoring Wayland `(cb, ce) = (-1, -1)` paints a visible caret at
the end of preedit instead of hiding it, and omitting `dockTop` overlay clipping lets prose selection
escape into `[1463, 1573]` with `0` autoscroll. -/
theorem mutant_w11_4_ignored_hidden_ime_caret_and_unclipped_dock_autoscroll :
    let badCaret := buggyAlwaysEndPreeditCaret "にほん"
    let curedCaret := ImeCaret.fromBytes "にほん" (-1) (-1)
    let (badTop, badBot) := visibleSelectionRange 0 1573 none
    let (goodTop, goodBot) := visibleSelectionRange 0 1573 (some 1463)
    badCaret.hidden = false ∧
    curedCaret.hidden = true ∧
    clampSelectionY 1510 badTop badBot ≥ 1463 ∧
    autoscrollDelta 1510 badTop badBot 36 18 = 0 ∧
    clampSelectionY 1510 goodTop goodBot < 1463 ∧
    autoscrollDelta 1510 goodTop goodBot 36 18 > 0 := by
  decide

end LeanUI.Spec
