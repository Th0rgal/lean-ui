import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Runtime
import LeanUI.Widgets.Composer
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.CommandPalette
import LeanUI.Kit.ContextMenu
/-!
# KitComposerCacheSpec — Modal Kit Text Isolation, Composer Selection/Scroll, Menu Clamping & LayoutCache

## Human Spec Card
- **Repository & Base Pin**: `Th0rgal/lean-ui` @ `fb88c49a4f7c38bbd45ae8b08b3d97257a6afa7e` (Wave 6A v3 `#31`)
- **Covered Files**:
  - `lean/LeanUI/Defs.lean` (`isTextInputEntity`, `isKitModalTextInputEntity`, `isComposerReturnEntity`)
  - `lean/LeanUI/Kernel.lean` (`isGraphemeBoundaryAt` ASCII fast-path equivalence & NKo `Extend` ranges)
  - `lean/LeanUI/Scene.lean` (`nodeShowsFocusRing` borderless modal palette chrome)
  - `lean/LeanUI/Runtime.lean` (`modalKitTextOwner`, `effectiveTextOwner`, `applyFocusTraps`,
    `stepEvent`, `effectiveEvent`, `applyEventRuns`)
  - `lean/LeanUI/Layout.lean` (`LayoutCacheKey`, `hashBoxStyleLayout`, `hashInlineRuns`,
    `hashScrollSpec`, `hashLayoutNode`, `layoutWithCache`)
  - `lean/LeanUI/Widgets/Composer.lean` (`revealRowInWheelTop`, `clickAt`, `dragTo`,
    `graphemeSpanClass`, `doubleClickSpan`, `localCursorWindow`, `editKey?`, `composerTextRuns`)
  - `lean/LeanUI/Kit/SidebarTree.lean` (`InlineRenameState.clickAtStops`, `clickAtPx`,
    `buildInlineRenameField`)
  - `lean/LeanUI/Kit/CommandPalette.lean` (`buildCommandPaletteWidget`)
  - `lean/LeanUI/Kit/ContextMenu.lean` (`maxMenuPanelHeightPx`, `clampedPanelHeightPx`,
    `primaryRect`, `secondaryRect`, `tertiaryRect`, `panelScrollYPx`, `onPointerMove`, `onKey`,
    `onScroll`)
- **Proved Guarantees**:
  1. **Modal `CommandPalette` (`910000`) & `InlineRename` (`810098`) Text Isolation (`W7-0`)**:
     `isTextInputEntity` admits `810098` and `910000` while `isComposerReturnEntity` restricts `.composerReturn`
     synthesis to `1`, `701`, and `604`; `applyFocusTraps` auto-focuses the innermost modal trap's primary text
     input (`pendingFocusTarget` taking precedence in `modalKitTextOwner` when multiple inputs exist) when opening a
     new modal with no admitted owner, and retires any `810098`/`910000` owner/pending target once it leaves
     `traps'.head?`; stale in-flight IME events from composer `1` are dropped across the modal-open transition, while
     active-modal `.text`, `.preedit`, `.imeBatch`, `Space`, and `Return` (even after `Tab` onto row `910100`) never
     mutate a background composer or fire `.composerReturn`.
  2. **Universal Grapheme-Safe `doubleClickSpan` Bounds & Line-Break Exclusion (`W7-1`)**:
     For every `chars : Array Char` and `rawHit : Nat`, `ComposerBuffer.doubleClickSpan chars rawHit = (anc?, hi)`
     satisfies `hi ≤ chars.size`, `isGraphemeBoundaryAt chars hi = true`, and whenever `anc? = some lo`,
     `lo < hi`, `isGraphemeBoundaryAt chars lo = true`, `chars[lo]! ≠ '\n'`, and `chars[lo]! ≠ '\r'`; trailing
     `'\n'` / `'\r'` rows collapse to `(none, chars.size)`.
  3. **Pointer-Drag Selection Viewport Auto-Scroll Including Oversized Rows (`W7-2`)**:
     `ComposerBuffer.revealRowInWheelTop` guarantees `nextTop ≤ row.top` unconditionally (clamping oversized rows
     `row.height > vpH` at `row.top` rather than scrolling past the row start) and full row containment
     `row.top + row.height ≤ nextTop + vpH` whenever `row.height ≤ vpH`, curing upward and downward offscreen drag.
  4. **Bounded Grapheme-Safe & Proportional `InlineRenameState` Click-to-Caret (`W7-3a`)**:
     `InlineRenameState.clickAtStops` and `InlineRenameState.clickAtPx` always satisfy `cursor ≤ ir.text.length`
     and `isGraphemeBoundaryAt = true`, tie-break equidistant stops rightward via `x > bestX`, and match
     proportional `IBM Plex Sans` stops on `"cafe\u0301"`, `"👨‍👩‍👧‍👦"`, and `"iiiiiiWWWW"`.
  5. **Window-Bounded 3-Level `ContextMenu` Panels (`8 ≤ winH`, `212 ≤ winW` X-clamp) & Continuity (`W7-3b`)**:
     For every window with `8 ≤ winH`, `primaryRect` and any open `secondaryRect` / `tertiaryRect` satisfy
     vertical containment `4 ≤ r.y ∧ r.bottom ≤ winH - 4` (and `4 ≤ (primaryRect ...).x ∧ (primaryRect ...).right ≤ winW - 4`
     for `212 ≤ winW`); submenus suppress when their parent row scrolls out of view; `onScroll` only mutates a panel
     physically containing `(lx, ly)` and never bounces back from `0px`; and `ContextMenu.onKey` `Down`/`Up` preserves
     continuity from `navAnchor` / `subOpen` after pointer-leave.
  6. **`LayoutCache` Soundness Under `CollisionFreeOn` & `isGraphemeBoundaryAt` Equivalence (`W7-4`, `W7-5`)**:
     Under per-trace collision-freeness (`CollisionFreeOn`), `layoutWithCache` returns exact `layoutNode` geometry
     and preserves `LayoutCacheTraceInv`; `hashLayoutNode` distinguishes changed `minHeight`/`maxHeight`, focus chrome,
     and 1-run glyph content (`"Hi"` vs `"Longer label text"` = `119px`); `isGraphemeBoundaryAt` is universally equal
     to full GB3–GB13 evaluation (`isGraphemeBoundaryAt_eq_refFull`); and UTF-8 `composerTextRuns` + 2-newline
     `editKey?` match reference character semantics across our multi-script corpus (ASCII, `" \u0301"`, CRLF, NKo,
     combining marks, and ZWJ/flag emoji).
- **Counterexample / Historical Bug Regression Witnesses**:
  - `mutant_w7_0_unregistered_palette_drops_text`
  - `mutant_w7_1_legacy_doubleclick_selects_newline_and_splits_grapheme`
  - `mutant_w7_2_unscrolled_drag_leaves_caret_offscreen`
  - `mutant_w7_3a_fixed7px_splits_grapheme_and_drifts`
  - `mutant_w7_3b_unclamped_menu_and_lost_anchor`
  - `mutant_w7_4_omitted_fields_return_stale_geometry`
  - `mutant_w7_5_naive_space_split_and_1newline_window`
- **Unchecked / TCB & Outside-Scope**:
  - `LayoutCache` uses 64-bit FNV-1a (`UInt64`) without storing full `LayoutNode` trees in cache entries; because
    `|LayoutCacheKey| > 2^64`, collisions are not runtime-detected and cache soundness assumes `CollisionFreeOn`
    across the active trace.
  - Views must publish focused text-input entity IDs in `focusableOrder` (or `pendingFocusTarget`) for `isFocusPresent`
    to admit keyboard/IME text routing.
  - Native HarfBuzz glyph shaping (`c/lean_ui_text.c`), Wayland protocol wire marshalling (`c/lean_ui_wayland.c`),
    and Vulkan presentation (`c/lean_ui_vulkan.c`) remain inside the C11 FFI TCB and are exercised by Tier-1/2 VM tests.
- **Reachable Positive Trace**:
  `modal_palette_isolates_background_composer_and_retires_on_close` opens `CommandPalette` over a focused background
  `ComposerBuffer` (`"draft"`), delivers `.text`, `.preedit`, `.imeBatch`, `Space`, `Tab` onto row `910100`, `Space`,
  `Tab` back to `910000`, and `Return` (closing the modal), proving the palette receives `"foo  "`, the background
  composer stays `"draft"` with `0` `.composerReturn` fires, and `910000` focus retires cleanly on close.
-/
namespace LeanUI.Spec

open LeanUI
open LeanUI.Widgets
open LeanUI.Kit.SidebarTree
open LeanUI.Kit.CommandPalette
open LeanUI.Kit.ContextMenu

/-! ## 1. Modal `CommandPalette` & `InlineRenameState` Text Admission, Isolation & Retirement (`W7-0`) -/

theorem kit_modal_inputs_are_text_entities :
    isTextInputEntity inlineRenameHitId = true ∧
    isTextInputEntity paletteCardHitId = true ∧
    isKitModalTextInputEntity inlineRenameHitId = true ∧
    isKitModalTextInputEntity paletteCardHitId = true ∧
    isComposerReturnEntity inlineRenameHitId = false ∧
    isComposerReturnEntity paletteCardHitId = false ∧
    isComposerReturnEntity 1 = true ∧
    nodeShowsFocusRing (some inlineRenameHitId)
      (BoxStyle.col 0 |>.withBorder (pxToSub 1) 0xFFFFFFFF) .container
      { owner := some inlineRenameHitId } true = false ∧
    nodeShowsFocusRing (some paletteCardHitId)
      (BoxStyle.col 0 |>.withBorder (pxToSub 1) 0xFFFFFFFF) .container
      { owner := some paletteCardHitId } true = false := by
  decide

theorem applyFocusTraps_autofocuses_modal_text_input {σ : Type}
    (rt : Runtime.RuntimeState σ) (inner : List EntityId) (rest : List (List EntityId))
    (tid : EntityId)
    (hne : ((inner :: rest) != rt.focus.traps) = true)
    (hnone : (rt.focus.setTraps (inner :: rest)).owner = none)
    (hfind : inner.find? isTextInputEntity = some tid) :
    (rt.applyFocusTraps (inner :: rest)).focus.owner = some tid ∧
    (rt.applyFocusTraps (inner :: rest)).pendingFocusTarget = some tid ∧
    (rt.applyFocusTraps (inner :: rest)).focusVisible = false := by
  have hmem : tid ∈ inner := List.mem_of_find?_eq_some hfind
  have hadm : ({ owner := none, traps := inner :: rest } : FocusState).admits tid = true := by
    simp [FocusState.admits, hmem]
  unfold Runtime.RuntimeState.applyFocusTraps
  dsimp only
  rw [hnone]
  dsimp only [Option.filter, Option.isNone]
  simp [hne, hfind, Runtime.isTextInputEntity, FocusState.request, FocusState.setTraps, hadm]

theorem applyFocusTraps_retires_closed_kit_modal_owner {σ : Type}
    (rt : Runtime.RuntimeState σ) (mid : EntityId)
    (hkit : isKitModalTextInputEntity mid = true)
    (hown : rt.focus.owner = some mid)
    (hpend : rt.pendingFocusTarget = some mid ∨ rt.pendingFocusTarget = none) :
    (rt.applyFocusTraps []).focus.owner = none ∧
    (rt.applyFocusTraps []).pendingFocusTarget = none := by
  unfold Runtime.RuntimeState.applyFocusTraps
  rcases hpend with hp | hp
  · by_cases htr : (([] : List (List EntityId)) != rt.focus.traps) = true
    · simp [htr, hown, hp, hkit, FocusState.setTraps, FocusState.admits]
    · have htrF : (([] : List (List EntityId)) != rt.focus.traps) = false := Bool.eq_false_iff.mpr htr
      simp [htrF, hown, hp, hkit, FocusState.setTraps, FocusState.admits]
  · by_cases htr : (([] : List (List EntityId)) != rt.focus.traps) = true
    · simp [htr, hown, hp, hkit, FocusState.setTraps, FocusState.admits]
    · have htrF : (([] : List (List EntityId)) != rt.focus.traps) = false := Bool.eq_false_iff.mpr htr
      simp [htrF, hown, hp, hkit, FocusState.setTraps, FocusState.admits]

structure ModalIsolationApp where
  bg : ComposerBuffer := { text := "draft", cursorOffset := 5 }
  bgReturnCount : Nat := 0
  rowActivations : Nat := 0
  pal : PaletteState := ({} : PaletteState).openFresh
  deriving Repr

def stepModalIsolation (rt : Runtime.RuntimeState ModalIsolationApp) (st : ModalIsolationApp)
    (ev : Event) : ModalIsolationApp × Damage :=
  if st.pal.isOpen then
    match ev with
    | .text s => ({ st with pal := st.pal.insertText s }, some ⟨0, 0, 100, 100⟩)
    | .preedit s _ _ => ({ st with pal := st.pal.setPreedit s }, some ⟨0, 0, 100, 100⟩)
    | .imeBatch _ _ c p _ _ =>
      ({ st with pal := (st.pal.insertText c).setPreedit p }, some ⟨0, 0, 100, 100⟩)
    | .key 0xff0d _ .pressed =>
      if rt.focus.owner == some paletteCardHitId then
        ({ st with pal := st.pal.close }, some ⟨0, 0, 100, 100⟩)
      else (st, none)
    | .activate id =>
      if id == paletteRowHitBase then
        ({ st with rowActivations := st.rowActivations + 1 }, some ⟨0, 0, 100, 100⟩)
      else (st, none)
    | .composerReturn _ => ({ st with bgReturnCount := st.bgReturnCount + 1 }, none)
    | _ => (st, none)
  else
    match ev with
    | .text s => ({ st with bg := st.bg.insertText s }, some ⟨0, 0, 100, 100⟩)
    | .composerReturn _ => ({ st with bgReturnCount := st.bgReturnCount + 1 }, none)
    | _ => (st, none)

/-- Reachable positive trace (`Summit-21`):
    1. Batch 1 opens `CommandPalette` (`910000`) over a focused background composer (`1`, `"draft"`):
       auto-focuses `910000`, admits XKB `.text "f"`, and drops any stale in-flight composer-`1` `.imeBatch`.
    2. Batch 2 (active modal session) delivers `.preedit`, `.imeBatch "oo"`, and `Space` (`0x20` + `" "`) to the
       palette even while `Tab`-focused on row `910100` (without activating `910100`), never fires `.composerReturn`
       on `Return`, retires `910000` focus on close, and drops trailing unowned `.text "leak?"`. -/
theorem modal_palette_isolates_background_composer_and_retires_on_close :
    let trapsOf (st : ModalIsolationApp) : List (List EntityId) :=
      if st.pal.isOpen then [[paletteCardHitId, paletteRowHitBase]] else []
    let rt0 : Runtime.RuntimeState ModalIsolationApp := {
      app := {}
      focus := { owner := some 1, traps := [] }
      focusableOrder := [1, paletteCardHitId, paletteRowHitBase] }
    let rtOpen := Runtime.applyEventBatch rt0 #[
      .text "f",
      .imeBatch 0 0 "stale" "" 0 0
    ] stepModalIsolation (focusTraps := trapsOf)
    let rt1 := Runtime.applyEventBatch rtOpen #[
      .preedit "p" 1 1,
      .imeBatch 0 0 "oo" "" 0 0,
      .key 0x20 0 .pressed,
      .text " ",
      .key 0xff09 0 .pressed,
      .key 0x20 0 .pressed,
      .text " ",
      .key 0xff09 0 .pressed,
      .key 0xff0d 0 .pressed,
      .text "leak?"
    ] stepModalIsolation (focusTraps := trapsOf)
    rtOpen.app.pal.query = "f" ∧
    rtOpen.focus.owner = some paletteCardHitId ∧
    rt1.app.pal.isOpen = false ∧
    rt1.app.pal.query = "foo  " ∧
    rt1.app.bg.text = "draft" ∧
    rt1.app.bgReturnCount = 0 ∧
    rt1.app.rowActivations = 0 ∧
    rt1.focus.owner = none ∧
    rt1.pendingFocusTarget = none := by
  decide

/-- Pre-Wave-7 buggy text-input gate omitting `810098` and `910000` and lacking modal trap auto-focus. -/
def buggyLegacyIsTextInput (id : EntityId) : Bool :=
  id == 1 || id == 701 || id == 604

def buggyStepPaletteText (focusOwner : Option EntityId) (focusOrder : List EntityId)
    (pal : PaletteState) (txt : String) : PaletteState :=
  let isInputNow := focusOwner.any (fun id => buggyLegacyIsTextInput id && focusOrder.contains id)
  if !isInputNow then pal else pal.insertText txt

/-- Negative mutant witness (`W7-0`): without `910000` in `isTextInputEntity`, printable text
    typed into an open `CommandPalette` (`focusOwner = some 910000` or `none`) is silently dropped. -/
theorem mutant_w7_0_unregistered_palette_drops_text :
    let pal0 := ({} : PaletteState).openFresh
    (buggyStepPaletteText (some paletteCardHitId) [paletteCardHitId] pal0 "x").query = "" ∧
    (buggyStepPaletteText none [paletteCardHitId] pal0 "x").query = "" ∧
    (pal0.insertText "x").query = "x" := by
  decide

/-! ## 2. Universal Grapheme-Safe `doubleClickSpan` Bounds & Line-Break Exclusion (`W7-1`) -/

private theorem prevGraphemePosAux_is_boundary (chars : Array Char) :
    ∀ k, isGraphemeBoundaryAt chars (prevGraphemePosAux chars k) = true
  | 0 => by simp [prevGraphemePosAux, isGraphemeBoundaryAt]
  | k + 1 => by
    unfold prevGraphemePosAux
    by_cases hb : isGraphemeBoundaryAt chars k = true
    · simp [hb]
    · simp [hb, prevGraphemePosAux_is_boundary chars k]

private theorem prevGraphemePosAux_lt (chars : Array Char) :
    ∀ k, 0 < k → prevGraphemePosAux chars k < k
  | 0, h => by omega
  | k + 1, _ => by
    unfold prevGraphemePosAux
    by_cases hb : isGraphemeBoundaryAt chars k = true
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => simp [prevGraphemePosAux]
      | succ m =>
        have ih := prevGraphemePosAux_lt chars (m + 1) (by omega)
        omega

private theorem prevGraphemePos_is_boundary (chars : Array Char) (cur : Nat) :
    isGraphemeBoundaryAt chars (prevGraphemePos chars cur) = true := by
  unfold prevGraphemePos
  cases hm : min cur chars.size with
  | zero => simp [isGraphemeBoundaryAt]
  | succ k => exact prevGraphemePosAux_is_boundary chars (k + 1)

theorem snapToGraphemeStart_is_boundary (chars : Array Char) (pos : Nat) :
    isGraphemeBoundaryAt chars (snapToGraphemeStart chars pos) = true := by
  unfold snapToGraphemeStart
  by_cases hb : isGraphemeBoundaryAt chars (min pos chars.size) = true
  · simp [hb]
  · simp [hb, prevGraphemePos_is_boundary]

theorem snapToGraphemeStart_le_min (chars : Array Char) (pos : Nat) :
    snapToGraphemeStart chars pos ≤ min pos chars.size := by
  unfold snapToGraphemeStart
  by_cases hb : isGraphemeBoundaryAt chars (min pos chars.size) = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, prevGraphemePos]
    have hmin : min (min pos chars.size) chars.size = min pos chars.size :=
      Nat.min_eq_left (Nat.min_le_right pos chars.size)
    rw [hmin]
    cases hm : min pos chars.size with
    | zero => dsimp only; omega
    | succ k =>
      dsimp only
      have hlt := prevGraphemePosAux_lt chars (k + 1) (by omega)
      omega

private theorem nextGraphemePosAux_invariants (chars : Array Char) :
    ∀ (fuel idx : Nat), idx ≤ chars.size → idx + fuel = chars.size →
      idx ≤ nextGraphemePosAux chars idx fuel ∧
      nextGraphemePosAux chars idx fuel ≤ chars.size ∧
      isGraphemeBoundaryAt chars (nextGraphemePosAux chars idx fuel) = true
  | 0, idx, _, hsum => by
    have heq : idx = chars.size := by omega
    subst heq
    simp [nextGraphemePosAux, isGraphemeBoundaryAt]
  | fuel + 1, idx, hle, hsum => by
    unfold nextGraphemePosAux
    have hlt : ¬ (idx ≥ chars.size) := by omega
    simp only [hlt, ↓reduceIte]
    by_cases hb : isGraphemeBoundaryAt chars idx = true
    · simp [hb, hle]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have ih := nextGraphemePosAux_invariants chars fuel (idx + 1) (by omega) (by omega)
      exact ⟨by omega, ih.2.1, ih.2.2⟩

private theorem nextGraphemePos_invariants (chars : Array Char) (cur : Nat) (hle : cur ≤ chars.size) :
    cur ≤ nextGraphemePos chars cur ∧
    nextGraphemePos chars cur ≤ chars.size ∧
    isGraphemeBoundaryAt chars (nextGraphemePos chars cur) = true := by
  unfold nextGraphemePos
  dsimp only
  have hmin : min cur chars.size = cur := Nat.min_eq_left hle
  rw [hmin]
  by_cases hlt : cur < chars.size
  · simp only [hlt, ↓reduceIte]
    have ih := nextGraphemePosAux_invariants chars (chars.size - (cur + 1)) (cur + 1) (by omega) (by omega)
    exact ⟨by omega, ih.2.1, ih.2.2⟩
  · simp only [hlt, ↓reduceIte]
    have heq : cur = chars.size := by omega
    subst heq
    exact ⟨Nat.le_refl _, Nat.le_refl _, by simp [isGraphemeBoundaryAt]⟩

private theorem stepGraphemeSpanBackAux_invariants (chars : Array Char) (cls : Nat) :
    ∀ (fuel cur : Nat),
      cur < chars.size →
      isGraphemeBoundaryAt chars cur = true →
      ComposerBuffer.graphemeSpanClass chars cur = cls →
      let lo := ComposerBuffer.stepGraphemeSpanBackAux chars cls cur fuel
      lo ≤ cur ∧ isGraphemeBoundaryAt chars lo = true ∧ ComposerBuffer.graphemeSpanClass chars lo = cls
  | 0, cur, _, hb, hcls => ⟨Nat.le_refl _, hb, hcls⟩
  | fuel + 1, cur, hlt, hb, hcls => by
    unfold ComposerBuffer.stepGraphemeSpanBackAux
    by_cases hz : cur == 0
    · have h0 : cur = 0 := eq_of_beq hz
      subst h0
      simp [hb, hcls]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hstep : (prevGraphemePos chars cur < cur &&
          ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars cur) == cls) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
        have hp_lt : prevGraphemePos chars cur < chars.size := Nat.lt_trans hstep.1 hlt
        have hp_b : isGraphemeBoundaryAt chars (prevGraphemePos chars cur) = true :=
          prevGraphemePos_is_boundary chars cur
        have hcond : (decide (prevGraphemePos chars cur < cur) &&
            (ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars cur) == cls)) = true := by
          simp [hstep.1, hstep.2]
        simp only [hcond, ↓reduceIte]
        have ih := stepGraphemeSpanBackAux_invariants chars cls fuel
          (prevGraphemePos chars cur) hp_lt hp_b hstep.2
        exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt hstep.1), ih.2.1, ih.2.2⟩
      · simp [hstep, hb, hcls]

private theorem stepGraphemeSpanFwdAux_invariants (chars : Array Char) (cls : Nat) :
    ∀ (fuel cur : Nat),
      cur ≤ chars.size →
      isGraphemeBoundaryAt chars cur = true →
      let hi := ComposerBuffer.stepGraphemeSpanFwdAux chars cls cur fuel
      cur ≤ hi ∧ hi ≤ chars.size ∧ isGraphemeBoundaryAt chars hi = true
  | 0, cur, hle, hb => ⟨Nat.le_refl _, hle, hb⟩
  | fuel + 1, cur, hle, hb => by
    unfold ComposerBuffer.stepGraphemeSpanFwdAux
    by_cases hge : cur ≥ chars.size
    · simp only [hge, ↓reduceIte]
      have heq : cur = chars.size := by omega
      subst heq
      exact ⟨Nat.le_refl _, Nat.le_refl _, by simp [isGraphemeBoundaryAt]⟩
    · simp only [hge, ↓reduceIte]
      by_cases hcls : (ComposerBuffer.graphemeSpanClass chars cur == cls) = true
      · simp only [hcls, ↓reduceIte]
        have hnxt := nextGraphemePos_invariants chars cur hle
        by_cases hgt : nextGraphemePos chars cur > cur
        · simp only [hgt, ↓reduceIte]
          have ih := stepGraphemeSpanFwdAux_invariants chars cls fuel
            (nextGraphemePos chars cur) hnxt.2.1 hnxt.2.2
          exact ⟨Nat.le_trans hnxt.1 ih.1, ih.2.1, ih.2.2⟩
        · simp only [hgt, ↓reduceIte]
          exact ⟨Nat.le_refl _, hle, hb⟩
      · simp only [hcls, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Nat.le_refl _, hle, hb⟩

private theorem graphemeSpanClass_nonzero_not_linebreak (chars : Array Char) (g : Nat)
    (h : ComposerBuffer.graphemeSpanClass chars g ≠ 0) :
    g < chars.size ∧ chars[g]! ≠ '\n' ∧ chars[g]! ≠ '\r' := by
  unfold ComposerBuffer.graphemeSpanClass at h
  by_cases hlt : g < chars.size
  · simp only [hlt, ↓reduceDIte] at h
    have hget : chars[g]! = chars[g] := getElem!_pos chars g hlt
    rw [hget]
    refine ⟨hlt, ?_, ?_⟩
    · intro hnl; simp [hnl] at h
    · intro hcr; simp [hcr] at h
  · simp [hlt] at h

theorem doubleClickSpan_trailing_newline_collapses (chars : Array Char) (rawHit : Nat)
    (hne : 0 < chars.size) (hge : chars.size ≤ rawHit)
    (hnl : chars[chars.size - 1]! = '\n' ∨ chars[chars.size - 1]! = '\r') :
    ComposerBuffer.doubleClickSpan chars rawHit = (none, chars.size) := by
  have hzero : (chars.size == 0) = false := by
    cases h : chars.size with
    | zero => omega
    | succ _ => rfl
  have hmin : min chars.size rawHit = chars.size := Nat.min_eq_left hge
  unfold ComposerBuffer.doubleClickSpan
  rcases hnl with h | h <;> simp [hzero, hmin, h]

/-- Universal contract (`Summit-22`): `doubleClickSpan` always returns grapheme-aligned endpoints
    within `[0, chars.size]`, with `lo < hi` and non-linebreak start scalar whenever `anc? = some lo`. -/
theorem doubleClickSpan_bounds_and_grapheme_aligned (chars : Array Char) (rawHit : Nat) :
    let res := ComposerBuffer.doubleClickSpan chars rawHit
    res.2 ≤ chars.size ∧
    isGraphemeBoundaryAt chars res.2 = true ∧
    (∀ lo, res.1 = some lo →
      lo < res.2 ∧
      isGraphemeBoundaryAt chars lo = true ∧
      chars[lo]! ≠ '\n' ∧
      chars[lo]! ≠ '\r') := by
  unfold ComposerBuffer.doubleClickSpan
  by_cases hz : (chars.size == 0) = true
  · have h0 : chars.size = 0 := eq_of_beq hz
    simp [h0, isGraphemeBoundaryAt]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < chars.size := by
      cases h : chars.size with
      | zero => simp [h] at hz
      | succ _ => omega
    by_cases hclamp : (min chars.size rawHit == chars.size) = true
    · simp only [hclamp, ↓reduceIte]
      by_cases hbr : (chars[chars.size - 1]! == '\n' || chars[chars.size - 1]! == '\r') = true
      · simp [hbr, isGraphemeBoundaryAt]
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte]
        have hg_lt : prevGraphemePos chars chars.size < chars.size := by
          unfold prevGraphemePos
          simp only [Nat.min_self]
          cases hm : chars.size with
          | zero => omega
          | succ k => exact prevGraphemePosAux_lt chars (k + 1) (by omega)
        have hg_b : isGraphemeBoundaryAt chars (prevGraphemePos chars chars.size) = true :=
          prevGraphemePos_is_boundary chars chars.size
        by_cases hcls0 : (ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars chars.size) == 0) = true
        · simp [hcls0, isGraphemeBoundaryAt]
        · simp only [hcls0, Bool.false_eq_true, ↓reduceIte]
          have hcls_ne : ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars chars.size) ≠ 0 := by
            intro h0; apply hcls0; exact beq_iff_eq.mpr h0
          have hback := stepGraphemeSpanBackAux_invariants chars
            (ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars chars.size))
            (prevGraphemePos chars chars.size) (prevGraphemePos chars chars.size)
            hg_lt hg_b rfl
          have hfwd := stepGraphemeSpanFwdAux_invariants chars
            (ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars chars.size))
            (chars.size - prevGraphemePos chars chars.size) (prevGraphemePos chars chars.size)
            (Nat.le_of_lt hg_lt) hg_b
          refine ⟨hfwd.2.1, hfwd.2.2, ?_⟩
          intro lo hsome
          by_cases heq : (ComposerBuffer.stepGraphemeSpanBackAux chars
              (ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars chars.size))
              (prevGraphemePos chars chars.size) (prevGraphemePos chars chars.size) ==
            ComposerBuffer.stepGraphemeSpanFwdAux chars
              (ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars chars.size))
              (prevGraphemePos chars chars.size) (chars.size - prevGraphemePos chars chars.size)) = true
          · simp [heq] at hsome
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
            subst hsome
            have hne_lh : ComposerBuffer.stepGraphemeSpanBackAux chars
                (ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars chars.size))
                (prevGraphemePos chars chars.size) (prevGraphemePos chars chars.size) ≠
              ComposerBuffer.stepGraphemeSpanFwdAux chars
                (ComposerBuffer.graphemeSpanClass chars (prevGraphemePos chars chars.size))
                (prevGraphemePos chars chars.size) (chars.size - prevGraphemePos chars chars.size) := by
              intro h1; apply heq; exact beq_iff_eq.mpr h1
            have hle_lh := Nat.le_trans hback.1 hfwd.1
            have hnb := graphemeSpanClass_nonzero_not_linebreak chars _ (by rw [hback.2.2]; exact hcls_ne)
            exact ⟨Nat.lt_of_le_of_ne hle_lh hne_lh, hback.2.1, hnb.2.1, hnb.2.2⟩
    · simp only [hclamp, Bool.false_eq_true, ↓reduceIte]
      have hclamp_lt : min chars.size rawHit < chars.size := by
        have hle := Nat.min_le_left chars.size rawHit
        have hne : min chars.size rawHit ≠ chars.size := by
          intro h1; apply hclamp; exact beq_iff_eq.mpr h1
        omega
      have hg_lt : snapToGraphemeStart chars (min chars.size rawHit) < chars.size := by
        have h1 := snapToGraphemeStart_le_min chars (min chars.size rawHit)
        have h2 : min (min chars.size rawHit) chars.size = min chars.size rawHit :=
          Nat.min_eq_left (Nat.le_of_lt hclamp_lt)
        omega
      have hg_b : isGraphemeBoundaryAt chars (snapToGraphemeStart chars (min chars.size rawHit)) = true :=
        snapToGraphemeStart_is_boundary chars (min chars.size rawHit)
      by_cases hcls0 : (ComposerBuffer.graphemeSpanClass chars
          (snapToGraphemeStart chars (min chars.size rawHit)) == 0) = true
      · simp [hcls0, Nat.le_of_lt hg_lt, hg_b]
      · simp only [hcls0, Bool.false_eq_true, ↓reduceIte]
        have hcls_ne : ComposerBuffer.graphemeSpanClass chars
            (snapToGraphemeStart chars (min chars.size rawHit)) ≠ 0 := by
          intro h0; apply hcls0; exact beq_iff_eq.mpr h0
        have hback := stepGraphemeSpanBackAux_invariants chars
          (ComposerBuffer.graphemeSpanClass chars (snapToGraphemeStart chars (min chars.size rawHit)))
          (snapToGraphemeStart chars (min chars.size rawHit))
          (snapToGraphemeStart chars (min chars.size rawHit))
          hg_lt hg_b rfl
        have hfwd := stepGraphemeSpanFwdAux_invariants chars
          (ComposerBuffer.graphemeSpanClass chars (snapToGraphemeStart chars (min chars.size rawHit)))
          (chars.size - snapToGraphemeStart chars (min chars.size rawHit))
          (snapToGraphemeStart chars (min chars.size rawHit))
          (Nat.le_of_lt hg_lt) hg_b
        refine ⟨hfwd.2.1, hfwd.2.2, ?_⟩
        intro lo hsome
        by_cases heq : (ComposerBuffer.stepGraphemeSpanBackAux chars
            (ComposerBuffer.graphemeSpanClass chars (snapToGraphemeStart chars (min chars.size rawHit)))
            (snapToGraphemeStart chars (min chars.size rawHit))
            (snapToGraphemeStart chars (min chars.size rawHit)) ==
          ComposerBuffer.stepGraphemeSpanFwdAux chars
            (ComposerBuffer.graphemeSpanClass chars (snapToGraphemeStart chars (min chars.size rawHit)))
            (snapToGraphemeStart chars (min chars.size rawHit))
            (chars.size - snapToGraphemeStart chars (min chars.size rawHit))) = true
        · simp [heq] at hsome
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
          subst hsome
          have hne_lh : ComposerBuffer.stepGraphemeSpanBackAux chars
              (ComposerBuffer.graphemeSpanClass chars (snapToGraphemeStart chars (min chars.size rawHit)))
              (snapToGraphemeStart chars (min chars.size rawHit))
              (snapToGraphemeStart chars (min chars.size rawHit)) ≠
            ComposerBuffer.stepGraphemeSpanFwdAux chars
              (ComposerBuffer.graphemeSpanClass chars (snapToGraphemeStart chars (min chars.size rawHit)))
              (snapToGraphemeStart chars (min chars.size rawHit))
              (chars.size - snapToGraphemeStart chars (min chars.size rawHit)) := by
            intro h1; apply heq; exact beq_iff_eq.mpr h1
          have hle_lh := Nat.le_trans hback.1 hfwd.1
          have hnb := graphemeSpanClass_nonzero_not_linebreak chars _ (by rw [hback.2.2]; exact hcls_ne)
          exact ⟨Nat.lt_of_le_of_ne hle_lh hne_lh, hback.2.1, hnb.2.1, hnb.2.2⟩

theorem doubleClickSpan_grapheme_boundaries_and_punct_combining :
    let accArr := "cafe\u0301 world".toList.toArray
    let famArr := "👨‍👩‍👧‍👦 family".toList.toArray
    let nlArr := "hello\n".toList.toArray
    let crlfArr := "!\r\n?".toList.toArray
    let pcArr := "-\u0301a".toList.toArray
    ComposerBuffer.doubleClickSpan accArr 3 = (some 0, 5) ∧
    ComposerBuffer.doubleClickSpan famArr 0 = (some 0, 7) ∧
    ComposerBuffer.doubleClickSpan nlArr 6 = (none, 6) ∧
    ComposerBuffer.doubleClickSpan nlArr 5 = (none, 5) ∧
    ComposerBuffer.doubleClickSpan crlfArr 1 = (none, 1) ∧
    ComposerBuffer.doubleClickSpan crlfArr 0 = (some 0, 1) ∧
    ComposerBuffer.doubleClickSpan pcArr 2 = (some 2, 3) ∧
    ComposerBuffer.doubleClickSpan pcArr 1 = (some 0, 2) ∧
    isGraphemeBoundaryAt pcArr 2 = true ∧
    isGraphemeBoundaryAt pcArr 1 = false := by
  decide

/-- Pre-Wave-7 scalar-wise `doubleClick` clamp & scan (`min (n - 1) rawHit` + `LeanUI.isWordChar`). -/
def buggyLegacyDoubleClickBack (chars : Array Char) (cls : Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if LeanUI.isWordChar chars[k]! == cls && chars[k]! != '\n' then
      buggyLegacyDoubleClickBack chars cls k
    else k + 1

def buggyLegacyDoubleClickSpan (chars : Array Char) (rawHit : Nat) : Option Nat × Nat :=
  let n := chars.size
  if n == 0 then (none, 0)
  else
    let hit := min (n - 1) rawHit
    let cls := LeanUI.isWordChar chars[hit]!
    let lo := buggyLegacyDoubleClickBack chars cls hit
    let hi := hit + 1
    (if lo == hi then none else some lo, hi)

/-- Negative mutant witness (`W7-1`): pre-Wave-7 `min (n - 1)` selects the preceding `'\n'` `(some 5, 6)`
    when double-clicking the empty row after `"hello\n"`, and splits `"-\u0301"` mid-grapheme at `1`
    when double-clicking `'a'` in `"-\u0301a"`. -/
theorem mutant_w7_1_legacy_doubleclick_selects_newline_and_splits_grapheme :
    let nlArr := "hello\n".toList.toArray
    let pcArr := "-\u0301a".toList.toArray
    buggyLegacyDoubleClickSpan nlArr 6 = (some 5, 6) ∧
    buggyLegacyDoubleClickSpan pcArr 2 = (some 1, 3) ∧
    isGraphemeBoundaryAt pcArr 1 = false := by
  decide

/-! ## 3. Pointer-Drag Selection Viewport Auto-Scroll (`W7-2`) -/

theorem revealRowInWheelTop_contains_row (top maxLines pos : Nat) (rows : List EditorRow)
    (vpOpt : Option SubPx) (row : EditorRow)
    (hrow : rows[editorRowIndex rows pos]? = some row) :
    let vpH := max 1 (vpOpt.getD (max 1 maxLines * pxToSub 18))
    ∃ nextTop,
      ComposerBuffer.revealRowInWheelTop (some top) maxLines rows pos vpOpt = some nextTop ∧
      nextTop ≤ row.top ∧
      (row.height ≤ vpH → row.top + row.height ≤ nextTop + vpH) := by
  dsimp only
  rcases row with ⟨rStart, rStops, rTop, rHeight⟩
  unfold ComposerBuffer.revealRowInWheelTop
  simp only [hrow]
  generalize max 1 (vpOpt.getD (max 1 maxLines * pxToSub 18)) = vp
  by_cases hlt : rTop < top
  · simp only [hlt, ↓reduceIte]
    exact ⟨rTop, rfl, Nat.le_refl _, fun hle => Nat.add_le_add_left hle rTop⟩
  · simp only [hlt, ↓reduceIte]
    have hge_top : top ≤ rTop := Nat.le_of_not_lt hlt
    by_cases hgt : rTop + rHeight > top + vp
    · simp only [hgt, ↓reduceIte]
      refine ⟨min rTop ((rTop + rHeight) - vp), rfl, Nat.min_le_left _ _, ?_⟩
      intro hle
      have hsub_le : (rTop + rHeight) - vp ≤ rTop :=
        Nat.sub_le_of_le_add (Nat.add_le_add_left hle rTop)
      rw [Nat.min_eq_right hsub_le]
      have hvp_le : vp ≤ rTop + rHeight :=
        Nat.le_trans (Nat.le_add_left vp top) (Nat.le_of_lt hgt)
      rw [Nat.sub_add_cancel hvp_le]
      exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]
      exact ⟨top, rfl, hge_top, fun _ => Nat.le_of_not_lt hgt⟩

def sample15Lines : String :=
  "line 0\nline 1\nline 2\nline 3\nline 4\nline 5\nline 6\nline 7\n" ++
  "line 8\nline 9\nline 10\nline 11\nline 12\nline 13\nline 14"

set_option maxRecDepth 8192 in
theorem dragTo_scrolls_wheelTop_above_below_and_oversized :
    let rows15 : List EditorRow := (List.range 15).map fun i =>
      let start := i * 7
      { start := start, stops := [(start, 0), (start + 6, pxToSub 42)],
        top := i * pxToSub 20, height := pxToSub 20 }
    let buf0 : ComposerBuffer := {
      text := sample15Lines, cursorOffset := 40, selectionAnchor := some 40,
      maxPillLines := 5, wheelTop := some (pxToSub 90) }
    let upDrag := buf0.dragTo rows15 0 (pxToSub 72)
    let dnDrag := buf0.dragTo rows15 0 (pxToSub 198)
    let tallRow : EditorRow := { start := 0, stops := [(0, 0)], top := pxToSub 30, height := pxToSub 120 }
    upDrag.wheelTop = some (pxToSub 60) ∧
    dnDrag.wheelTop = some (pxToSub 110) ∧
    ComposerBuffer.revealRowInWheelTop (some 0) 5 [tallRow] 0 (some (pxToSub 90)) = some (pxToSub 30) := by
  decide

def buggyDragWithoutWheelReveal (buf : ComposerBuffer) (rows : List EditorRow)
    (relXSub relYSub : Int) : ComposerBuffer :=
  let pos := buf.displayToCommittedScalar (hitTestEditorRows rows relXSub relYSub)
  { buf with cursorOffset := pos, selectionAnchor := buf.selectionAnchor }

set_option maxRecDepth 8192 in
/-- Negative mutant witness (`W7-2`): leaving `wheelTop` untouched on `dragTo` strands the dragged
    caret at `y = 60px` above `wheelTop = 90px` and at `y = 180..200px` below `90 + 90 = 180px`. -/
theorem mutant_w7_2_unscrolled_drag_leaves_caret_offscreen :
    let rows15 : List EditorRow := (List.range 15).map fun i =>
      let start := i * 7
      { start := start, stops := [(start, 0), (start + 6, pxToSub 42)],
        top := i * pxToSub 20, height := pxToSub 20 }
    let buf0 : ComposerBuffer := {
      text := sample15Lines, cursorOffset := 40, selectionAnchor := some 40,
      maxPillLines := 5, wheelTop := some (pxToSub 90) }
    let buggyUp := buggyDragWithoutWheelReveal buf0 rows15 0 (pxToSub 72)
    let rowUp := rows15[editorRowIndex rows15 buggyUp.cursorOffset]!
    buggyUp.wheelTop = some (pxToSub 90) ∧
    rowUp.top < pxToSub 90 := by
  decide

/-! ## 4. Grapheme-Safe & Proportional `InlineRenameState` Click-to-Caret (`W7-3a`) -/

theorem clickAtStops_always_grapheme_boundary (ir : InlineRenameState) (relXSub : Int)
    (stops : List (Nat × SubPx)) :
    let arr := ir.text.toList.toArray
    (ir.clickAtStops relXSub stops).cursor ≤ ir.text.length ∧
    isGraphemeBoundaryAt arr (ir.clickAtStops relXSub stops).cursor = true ∧
    (ir.clickAtStops relXSub stops).selectAll = false := by
  refine ⟨?_, ?_, rfl⟩
  · unfold InlineRenameState.clickAtStops
    dsimp only
    have hsz : ir.text.toList.toArray.size = ir.text.length := by
      simp [List.size_toArray, String.length_toList]
    rw [← hsz]
    exact Nat.le_trans (snapToGraphemeStart_le_min _ _) (Nat.min_le_right _ _)
  · unfold InlineRenameState.clickAtStops
    dsimp only
    exact snapToGraphemeStart_is_boundary ir.text.toList.toArray _

theorem clickAtPx_always_grapheme_boundary (ir : InlineRenameState) (relXPx : Int)
    (avgCharPx : Nat) :
    (ir.clickAtPx relXPx avgCharPx).cursor ≤ ir.text.length ∧
    isGraphemeBoundaryAt ir.text.toList.toArray (ir.clickAtPx relXPx avgCharPx).cursor = true := by
  unfold InlineRenameState.clickAtPx
  by_cases he : ir.text.toList.toArray.isEmpty = true
  · simp [he, isGraphemeBoundaryAt]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(clickAtStops_always_grapheme_boundary ir _ _).1,
      (clickAtStops_always_grapheme_boundary ir _ _).2.1⟩

theorem clickAtPx_reproducer_suite :
    ((InlineRenameState.start "r" "cafe\u0301").clickAtPx 34).cursor = 5 ∧
    ((InlineRenameState.start "r" "👨‍👩‍👧‍👦").clickAtPx 13).cursor = 0 ∧
    ((InlineRenameState.start "r" "👨‍👩‍👧‍👦").clickAtPx 48).cursor = 7 ∧
    ((InlineRenameState.start "r" "iiiiiiWWWW").clickAtPx 34).cursor = 7 ∧
    ((InlineRenameState.start "r" "iiiiiiWWWW").clickAtPx 48).cursor = 8 ∧
    ((InlineRenameState.start "r" "ab").clickAtStops 50 [(2, 100), (0, 0)]).cursor = 2 := by
  decide

def buggyFixed7PxClick (ir : InlineRenameState) (relXPx : Int) (avgCharPx : Nat := 7) : Nat :=
  let len := ir.text.length
  let step := max 1 avgCharPx
  min len ((max 0 (relXPx - 6) + Int.ofNat (step / 2)).toNat / step)

/-- Negative mutant witness (`W7-3a`): fixed `7px` scalar division splits `"cafe\u0301"` at `4`
    (between `'e'` and `'\u0301'`), splits `"👨‍👩‍👧‍👦"` at `1` and `6`, and drifts to `6` on `"iiiiiiWWWW"` at `48px`. -/
theorem mutant_w7_3a_fixed7px_splits_grapheme_and_drifts :
    buggyFixed7PxClick (InlineRenameState.start "r" "cafe\u0301") 34 = 4 ∧
    isGraphemeBoundaryAt "cafe\u0301".toList.toArray 4 = false ∧
    buggyFixed7PxClick (InlineRenameState.start "r" "👨‍👩‍👧‍👦") 13 = 1 ∧
    isGraphemeBoundaryAt "👨‍👩‍👧‍👦".toList.toArray 1 = false ∧
    buggyFixed7PxClick (InlineRenameState.start "r" "iiiiiiWWWW") 48 = 6 := by
  decide

/-! ## 5. Window-Bounded 3-Level `ContextMenu` Panels & Post-Leave Continuity (`W7-3b`) -/

private theorem clampedPanelHeightPx_le_winH (items : Array MenuItem) (winH : Int) (hwin : 8 ≤ winH) :
    clampedPanelHeightPx items winH ≤ winH - 8 := by
  unfold clampedPanelHeightPx maxMenuPanelHeightPx
  have hmax : max (0 : Int) (winH - 8) = winH - 8 := by omega
  rw [hmax]
  exact Int.min_le_right _ _

theorem primaryRect_contained_in_window (cm : ContextMenuState) (winW winH : Int)
    (hwin : 8 ≤ winH) :
    4 ≤ (primaryRect cm winW winH).y ∧
    (primaryRect cm winW winH).bottom ≤ winH - 4 ∧
    (primaryMenuWidthPx + 8 ≤ winW →
      4 ≤ (primaryRect cm winW winH).x ∧ (primaryRect cm winW winH).right ≤ winW - 4) := by
  have hmh := clampedPanelHeightPx_le_winH cm.items winH hwin
  unfold primaryRect Rect.bottom Rect.right primaryMenuWidthPx
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  intro hw
  omega

theorem secondaryRect_contained_in_window (cm : ContextMenuState) (winW winH : Int) (r : Rect)
    (hwin : 8 ≤ winH) (hs : secondaryRect cm winW winH = some r) :
    4 ≤ r.y ∧ r.bottom ≤ winH - 4 := by
  unfold secondaryRect at hs
  dsimp [Bind.bind, Option.bind] at hs
  cases hsub : cm.subOpen with
  | none => simp [hsub] at hs
  | some pIdx =>
    rw [hsub] at hs
    dsimp at hs
    cases hpar : cm.items[pIdx]? with
    | none => simp [hpar] at hs
    | some parent =>
      rw [hpar] at hs
      dsimp at hs
      split at hs
      · simp at hs
      · split at hs
        · simp at hs
        · simp only [Option.some.injEq] at hs
          subst hs
          have hsh := clampedPanelHeightPx_le_winH parent.submenu winH hwin
          unfold Rect.bottom
          dsimp only
          omega

theorem tertiaryRect_contained_in_window (cm : ContextMenuState) (winW winH : Int) (r : Rect)
    (hwin : 8 ≤ winH) (ht : tertiaryRect cm winW winH = some r) :
    4 ≤ r.y ∧ r.bottom ≤ winH - 4 := by
  unfold tertiaryRect at ht
  dsimp [Bind.bind, Option.bind] at ht
  cases hsub : cm.subOpen with
  | none => simp [hsub] at ht
  | some pIdx =>
    rw [hsub] at ht
    dsimp at ht
    cases hpar : cm.items[pIdx]? with
    | none => simp [hpar] at ht
    | some parent =>
      rw [hpar] at ht
      dsimp at ht
      cases hsub2 : cm.sub2Open with
      | none => simp [hsub2] at ht
      | some sIdx =>
        rw [hsub2] at ht
        dsimp at ht
        cases hsp : parent.submenu[sIdx]? with
        | none => simp [hsp] at ht
        | some subParent =>
          rw [hsp] at ht
          dsimp at ht
          split at ht
          · simp at ht
          · cases hsr : secondaryRect cm winW winH with
            | none => simp [hsr] at ht
            | some sr =>
              rw [hsr] at ht
              dsimp at ht
              split at ht
              · simp at ht
              · simp only [Option.some.injEq] at ht
                subst ht
                have hle := clampedPanelHeightPx_le_winH subParent.submenu winH hwin
                unfold Rect.bottom
                dsimp only
                omega

def sample25MenuItems : Array MenuItem :=
  #[MenuItem.action "a0" "I0", MenuItem.action "a1" "I1", MenuItem.action "a2" "I2",
    MenuItem.action "a3" "I3", MenuItem.action "a4" "I4", MenuItem.action "a5" "I5",
    MenuItem.action "a6" "I6", MenuItem.action "a7" "I7", MenuItem.action "a8" "I8",
    MenuItem.action "a9" "I9", MenuItem.action "a10" "I10", MenuItem.action "a11" "I11",
    MenuItem.action "a12" "I12", MenuItem.action "a13" "I13", MenuItem.action "a14" "I14",
    MenuItem.action "a15" "I15", MenuItem.action "a16" "I16", MenuItem.action "a17" "I17",
    MenuItem.action "a18" "I18", MenuItem.action "a19" "I19", MenuItem.action "a20" "I20",
    MenuItem.action "a21" "I21", MenuItem.action "a22" "I22", MenuItem.action "a23" "I23",
    MenuItem.action "a24" "I24"]

def sampleSub25MenuItems : Array MenuItem :=
  #[MenuItem.folderSubmenu "sub2" "Sub2" sample25MenuItems,
    MenuItem.action "a1" "I1", MenuItem.action "a2" "I2",
    MenuItem.action "a3" "I3", MenuItem.action "a4" "I4", MenuItem.action "a5" "I5",
    MenuItem.action "a6" "I6", MenuItem.action "a7" "I7", MenuItem.action "a8" "I8",
    MenuItem.action "a9" "I9", MenuItem.action "a10" "I10", MenuItem.action "a11" "I11",
    MenuItem.action "a12" "I12", MenuItem.action "a13" "I13", MenuItem.action "a14" "I14",
    MenuItem.action "a15" "I15", MenuItem.action "a16" "I16", MenuItem.action "a17" "I17",
    MenuItem.action "a18" "I18", MenuItem.action "a19" "I19", MenuItem.action "a20" "I20",
    MenuItem.action "a21" "I21", MenuItem.action "a22" "I22", MenuItem.action "a23" "I23",
    MenuItem.action "a24" "I24"]

def sampleRoot25MenuItems : Array MenuItem :=
  #[MenuItem.action "a0" "I0",
    MenuItem.folderSubmenu "sub" "Sub" sampleSub25MenuItems,
    MenuItem.action "a2" "I2",
    MenuItem.action "a3" "I3", MenuItem.action "a4" "I4", MenuItem.action "a5" "I5",
    MenuItem.action "a6" "I6", MenuItem.action "a7" "I7", MenuItem.action "a8" "I8",
    MenuItem.action "a9" "I9", MenuItem.action "a10" "I10", MenuItem.action "a11" "I11",
    MenuItem.action "a12" "I12", MenuItem.action "a13" "I13", MenuItem.action "a14" "I14",
    MenuItem.action "a15" "I15", MenuItem.action "a16" "I16", MenuItem.action "a17" "I17",
    MenuItem.action "a18" "I18", MenuItem.action "a19" "I19", MenuItem.action "a20" "I20",
    MenuItem.action "a21" "I21", MenuItem.action "a22" "I22", MenuItem.action "a23" "I23",
    MenuItem.action "a24" "I24"]

theorem contextMenu_tall_scroll_zero_and_post_leave_key_continuity :
    let rootItems := sampleRoot25MenuItems
    let cmTall : ContextMenuState := {
      x := 700, y := 400, items := rootItems,
      subOpen := some 1, sub2Open := some 0, sub2Hovered := some 24 }
    let r0 := primaryRect cmTall 820 540
    let r1 := (secondaryRect cmTall 820 540).getD ⟨0, 0, 0, 0⟩
    let r2 := (tertiaryRect cmTall 820 540).getD ⟨0, 0, 0, 0⟩
    let s2 := tertiaryScrollYPx cmTall 820 540
    let cmScrolledSub := LeanUI.Kit.ContextMenu.onScroll cmTall 820 540 (r0.x + 20) (r0.y + 40) (pxToSub 220)
    let cmPlain0 : ContextMenuState := {
      x := 100, y := 100
      items := #[MenuItem.action "a" "A", MenuItem.action "b" "B", MenuItem.action "c" "C"] }
    let cmPlainHov := LeanUI.Kit.ContextMenu.onPointerMove cmPlain0 820 540 120 140
    let cmPlainLeave := LeanUI.Kit.ContextMenu.onPointerMove cmPlainHov 820 540 10 10
    let (afterPlainDown, _) := LeanUI.Kit.ContextMenu.onKey cmPlainLeave 0xff54
    let cmWheelBack0 := LeanUI.Kit.ContextMenu.onScroll
      { x := 100, y := 10, items := rootItems, subOpen := some 20,
        scrollPrimaryPx := 30, manualScrollPrimary := true }
      820 540 120 50 (-Int.ofNat (pxToSub 60))
    let cmWheelOutside := LeanUI.Kit.ContextMenu.onScroll cmTall 820 540 10 10 (pxToSub 220)
    r0.bottom ≤ 536 ∧ r1.bottom ≤ 536 ∧ r2.bottom ≤ 536 ∧
    s2 > 0 ∧
    hitTertiaryAt cmTall 820 540 (r2.x + 20) (r2.bottom - 10) = some 24 ∧
    secondaryRect cmScrolledSub 820 540 = none ∧
    cmWheelOutside.scrollPrimaryPx = cmTall.scrollPrimaryPx ∧
    cmWheelOutside.scrollSecondaryPx = cmTall.scrollSecondaryPx ∧
    cmWheelOutside.scrollTertiaryPx = cmTall.scrollTertiaryPx ∧
    cmPlainHov.hovered = some 1 ∧
    cmPlainLeave.hovered = none ∧
    afterPlainDown.bind (·.hovered) = some 2 ∧
    primaryScrollYPx cmWheelBack0 820 540 = 0 := by
  decide

def buggyUnclampedPrimaryRect (cm : ContextMenuState) (winW winH : Int) : Rect :=
  let mh := panelHeightPx cm.items
  let mx := max 4 (min cm.x (max 4 (winW - primaryMenuWidthPx - 4)))
  let my := max 4 (min cm.y (max 4 (winH - mh - 4)))
  ⟨mx, my, primaryMenuWidthPx, mh⟩

def buggyOnKeyDownWithoutAnchor (cm : ContextMenuState) : Option Nat :=
  match cm.hovered with
  | none => if cm.items.isEmpty then none else some 0
  | some idx => if idx + 1 < cm.items.size then some (idx + 1) else some 0

/-- Negative mutant witness (`W7-3b`): unclamped `panelHeightPx` overflows an `820×540` window to `y = 712 > 536`,
    and dropping `navAnchor` / `subOpen` fallback resets `Down` after pointer-leave back to row `0` instead of `2`. -/
theorem mutant_w7_3b_unclamped_menu_and_lost_anchor :
    let items25 := sample25MenuItems
    let cmTall : ContextMenuState := { x := 700, y := 400, items := items25 }
    let cmLeave : ContextMenuState := {
      x := 100, y := 100
      items := #[MenuItem.action "a" "A",
                 MenuItem.folderSubmenu "p" "P" #[MenuItem.action "c" "C"],
                 MenuItem.action "b" "B"]
      hovered := none, subOpen := some 1, inSub := false }
    (buggyUnclampedPrimaryRect cmTall 820 540).bottom = 712 ∧
    (primaryRect cmTall 820 540).bottom = 536 ∧
    buggyOnKeyDownWithoutAnchor cmLeave = some 0 ∧
    (LeanUI.Kit.ContextMenu.onKey cmLeave 0xff54).1.bind (·.hovered) = some 2 := by
  decide

/-! ## 6. `LayoutCache` Soundness & Universal `isGraphemeBoundaryAt` Equivalence (`W7-4`, `W7-5`) -/

/-- One complete query tuple to `layoutWithCache`. -/
structure LayoutQuery where
  scale120 : Nat
  focusOwner : Option EntityId
  focusColor : Color
  availW : SubPx
  availH : SubPx
  root : LayoutNode

@[inline] def LayoutQuery.cacheKey (q : LayoutQuery) : LayoutCacheKey :=
  { nodeHash := hashLayoutNode q.root
    availW := q.availW
    availH := q.availH
    scale120 := q.scale120
    focusOwner := q.focusOwner
    focusColor := q.focusColor }

@[inline] def LayoutQuery.eval (q : LayoutQuery) : ComputedBox :=
  layoutNode q.scale120 q.focusOwner q.focusColor 0 0 q.availW q.availH q.root

def LayoutCacheTraceInv (c : LayoutCache) (trace : List LayoutQuery) : Prop :=
  ∀ e, e ∈ c.lru.entries → ∃ q', q' ∈ trace ∧ e.1 = hashLayoutKey q'.cacheKey ∧ e.2 = q'.eval

private theorem mem_dropHash_layout {β : Type} :
    ∀ (es : List (UInt64 × β)) (k : UInt64) (e : UInt64 × β),
      e ∈ LeanUI.V2.LruCache.dropHash es k → e ∈ es
  | [], _, _, h => by simp [LeanUI.V2.LruCache.dropHash] at h
  | (_, _) :: rest, k, e, hm => by
    unfold LeanUI.V2.LruCache.dropHash at hm
    split at hm
    · exact List.mem_cons_of_mem _ (mem_dropHash_layout rest k e hm)
    · cases List.mem_cons.mp hm with
      | inl h => exact h ▸ List.mem_cons_self
      | inr h => exact List.mem_cons_of_mem _ (mem_dropHash_layout rest k e h)

/-- Per-trace soundness of `layoutWithCache` (`Summit-25`): whenever `hashLayoutKey ∘ cacheKey` has no
    64-bit collision across `trace`, `layoutWithCache` returns the exact `layoutNode` result and preserves
    `LayoutCacheTraceInv` on both cache hits (`touch`) and cache misses (`insert`). -/
theorem layoutWithCache_sound (cache : LayoutCache) (trace : List LayoutQuery) (q : LayoutQuery)
    (hinv : LayoutCacheTraceInv cache trace)
    (hcf : CollisionFreeOn (fun x : LayoutQuery => hashLayoutKey x.cacheKey) trace)
    (hq : q ∈ trace) :
    let (res, cache') := layoutWithCache cache q.scale120 q.focusOwner q.focusColor q.availW q.availH q.root
    res = q.eval ∧ LayoutCacheTraceInv cache' trace := by
  unfold layoutWithCache LayoutCache.lookup LeanUI.V2.LruCache.lookup
  dsimp only
  change (match (List.find? (fun x => x.1 == hashLayoutKey q.cacheKey) cache.lru.entries).map Prod.snd with
    | some computed =>
      let lru' := cache.lru.touch hashLayoutKey q.cacheKey
      (computed, { cache with hits := cache.hits + 1, lru := lru', entries := lru'.entries })
    | none =>
      let computed := q.eval
      let cache' := cache.insert hashLayoutKey q.cacheKey computed
      (computed, { cache' with misses := cache'.misses + 1 })) |> fun (res, cache') =>
        res = q.eval ∧ LayoutCacheTraceInv cache' trace
  cases hfind : cache.lru.entries.find? (fun x => x.1 == hashLayoutKey q.cacheKey) with
  | none =>
    dsimp only [Option.map]
    refine ⟨rfl, ?_⟩
    intro e he
    unfold LayoutCache.insert LeanUI.V2.LruCache.insert at he
    dsimp only at he
    cases List.mem_cons.mp (List.mem_of_mem_take he) with
    | inl h => exact ⟨q, hq, by rw [h], by rw [h]⟩
    | inr h => exact hinv e (mem_dropHash_layout _ _ _ h)
  | some entry =>
    dsimp only [Option.map]
    have hmem : entry ∈ cache.lru.entries := List.mem_of_find?_eq_some hfind
    have hpred : (entry.1 == hashLayoutKey q.cacheKey) = true :=
      List.find?_some (p := fun x : UInt64 × ComputedBox => x.1 == hashLayoutKey q.cacheKey) hfind
    obtain ⟨q', hq', h1, h2⟩ := hinv entry hmem
    have hhash : hashLayoutKey q'.cacheKey = hashLayoutKey q.cacheKey := by
      rw [← h1]; exact beq_iff_eq.mp hpred
    have hq_eq : q' = q := hcf q' hq' q hq hhash
    have hval : entry.2 = q.eval := by rw [h2, hq_eq]
    refine ⟨hval, ?_⟩
    intro e he
    unfold LeanUI.V2.LruCache.touch LeanUI.V2.LruCache.lookup at he
    dsimp only at he
    rw [hfind] at he
    dsimp only [Option.map] at he
    unfold LeanUI.V2.LruCache.insert at he
    dsimp only at he
    cases List.mem_cons.mp (List.mem_of_mem_take he) with
    | inl h => exact ⟨q, hq, by rw [h], by rw [h, hval]⟩
    | inr h => exact hinv e (mem_dropHash_layout _ _ _ h)

set_option maxRecDepth 65536 in
theorem hashLayoutNode_distinguishes_height_focusColor_and_text_content :
    let parentStyle := BoxStyle.row 0 |>.withAlign .start
    let box20 : LayoutNode := .box (some 1) parentStyle
      [.box none (BoxStyle.row 0 |>.withFixedSize (pxToSub 100) (pxToSub 20)) []]
    let box90 : LayoutNode := .box (some 1) parentStyle
      [.box none (BoxStyle.row 0 |>.withFixedSize (pxToSub 100) (pxToSub 90)) []]
    let txtHi : LayoutNode := .box none parentStyle
      [.text none (BoxStyle.row 0) (pxToSub 20) [composerSynthRun {} "Hi"]]
    let txtLong : LayoutNode := .box none parentStyle
      [.text none (BoxStyle.row 0) (pxToSub 20) [composerSynthRun {} "Longer label text"]]
    let (_, c1) := layoutWithCache {} 192 (some 1) 0x58A6FFFF (pxToSub 200) (pxToSub 120) box20
    let (res90, c2) := layoutWithCache c1 192 (some 1) 0x58A6FFFF (pxToSub 200) (pxToSub 120) box90
    let (_, c3) := layoutWithCache c2 192 (some 1) 0xFF0000FF (pxToSub 200) (pxToSub 120) box90
    let (_, ct1) := layoutWithCache {} 192 none 0 (pxToSub 200) (pxToSub 120) txtHi
    let (resLong, ct2) := layoutWithCache ct1 192 none 0 (pxToSub 200) (pxToSub 120) txtLong
    hashLayoutNode box20 != hashLayoutNode box90 ∧
    hashLayoutNode txtHi != hashLayoutNode txtLong ∧
    c2.hits = 0 ∧
    c3.hits = 0 ∧
    (res90.children.headD default).rectSub.h = Int.ofNat (pxToSub 90) ∧
    ct2.hits = 0 ∧
    (resLong.children.headD default).rectSub.w = Int.ofNat (pxToSub 119) := by
  decide

def buggyHashLayoutNode : LayoutNode → UInt64
  | .box id s children =>
    let h0 := mixU64 14695981039346656037 (match id with | none => 0 | some i => i.toUInt64 + 1)
    buggyHashList (mixU64 (mixU64 (mixU64 h0 s.basis.toUInt64) s.grow.toUInt64) s.gap.toUInt64) children
  | .text id s lh runs =>
    let h0 := mixU64 14695981039346656037 (match id with | none => 0 | some i => i.toUInt64 + 2)
    mixU64 (mixU64 (mixU64 h0 s.basis.toUInt64) lh.toUInt64) runs.length.toUInt64
  | .scroll id s sc child =>
    let h0 := mixU64 14695981039346656037 (match id with | none => 0 | some i => i.toUInt64 + 3)
    mixU64 (mixU64 (mixU64 (mixU64 h0 sc.offsetX.toUInt64) sc.offsetY.toUInt64) s.basis.toUInt64)
      (buggyHashLayoutNode child)
where
  buggyHashList (acc : UInt64) : List LayoutNode → UInt64
    | [] => acc
    | c :: cs => buggyHashList (mixU64 acc (buggyHashLayoutNode c)) cs

def buggyLayoutWithCache (cache : LayoutCache) (scale120 : Nat) (focusOwner : Option EntityId)
    (focusColor : Color) (availW availH : SubPx) (root : LayoutNode) : ComputedBox × LayoutCache :=
  let key : LayoutCacheKey := {
    nodeHash := buggyHashLayoutNode root
    availW := availW, availH := availH, scale120 := scale120, focusOwner := focusOwner }
  match cache.lookup hashLayoutKey key with
  | some computed => (computed, { cache with hits := cache.hits + 1 })
  | none =>
    let computed := layoutNode scale120 focusOwner focusColor 0 0 availW availH root
    (computed, cache.insert hashLayoutKey key computed)

set_option maxRecDepth 65536 in
/-- Negative mutant witness (`W7-4`): omitting `minHeight`/`maxHeight` and `.text` glyph runs from
    `hashLayoutNode` returns stale height `20px` instead of `90px` on `box90` and stale width `14px`
    instead of `119px` on `"Longer label text"`. -/
theorem mutant_w7_4_omitted_fields_return_stale_geometry :
    let parentStyle := BoxStyle.row 0 |>.withAlign .start
    let box20 : LayoutNode := .box none parentStyle
      [.box none (BoxStyle.row 0 |>.withFixedSize (pxToSub 100) (pxToSub 20)) []]
    let box90 : LayoutNode := .box none parentStyle
      [.box none (BoxStyle.row 0 |>.withFixedSize (pxToSub 100) (pxToSub 90)) []]
    let txtHi : LayoutNode := .box none parentStyle
      [.text none (BoxStyle.row 0) (pxToSub 20) [composerSynthRun {} "Hi"]]
    let txtLong : LayoutNode := .box none parentStyle
      [.text none (BoxStyle.row 0) (pxToSub 20) [composerSynthRun {} "Longer label text"]]
    let (_, bc1) := buggyLayoutWithCache {} 192 none 0 (pxToSub 200) (pxToSub 120) box20
    let (stale90, bc2) := buggyLayoutWithCache bc1 192 none 0 (pxToSub 200) (pxToSub 120) box90
    let (_, bct1) := buggyLayoutWithCache {} 192 none 0 (pxToSub 200) (pxToSub 120) txtHi
    let (staleLong, bct2) := buggyLayoutWithCache bct1 192 none 0 (pxToSub 200) (pxToSub 120) txtLong
    bc2.hits = 1 ∧
    (stale90.children.headD default).rectSub.h = Int.ofNat (pxToSub 20) ∧
    bct2.hits = 1 ∧
    (staleLong.children.headD default).rectSub.w = Int.ofNat (pxToSub 14) := by
  decide

/-- Full GB3–GB13 UAX #29 boundary evaluation without the `< 0x80` ASCII fast-path branch (`Summit-26`). -/
def refIsGraphemeBoundaryFull (chars : Array Char) (idx : Nat) : Bool :=
  if idx == 0 || idx ≥ chars.size then true
  else
    let prev := chars[idx - 1]!
    let curr := chars[idx]!
    if prev == '\r' && curr == '\n' then false
    else if isGraphemeControl prev || isGraphemeControl curr then true
    else if isHangulPairJoined prev curr then false
    else if isGraphemeExtend curr || isZWJ curr then false
    else if isGraphemePrepend prev then false
    else if isIndicConsonant curr && hasPrecedingIndicConjunct chars false idx then false
    else if isZWJ prev && isExtendedPictographic curr && hasPrecedingPictographic chars (idx - 1) then false
    else if isRegionalIndicator prev && isRegionalIndicator curr && (countPrecedingRI chars idx) % 2 == 1 then false
    else true

private def charHasNoNonAsciiJoin (c : Char) : Bool :=
  !isHangulL c && !isHangulLV c && !isHangulV c && !isHangulLVT c && !isHangulT c &&
  !isGraphemeExtend c && !isZWJ c && !isGraphemePrepend c && !isIndicConsonant c &&
  !isRegionalIndicator c && !isExtendedPictographic c

private def allCharsBelowNoNonAsciiJoin : Nat → Bool
  | 0 => true
  | k + 1 => charHasNoNonAsciiJoin (Char.ofNat k) && allCharsBelowNoNonAsciiJoin k

set_option maxRecDepth 65536 in
private theorem allCharsBelow_128 : allCharsBelowNoNonAsciiJoin 128 = true := by decide

private theorem charHasNoNonAsciiJoin_of_below :
    ∀ (bound k : Nat), k < bound → allCharsBelowNoNonAsciiJoin bound = true →
      charHasNoNonAsciiJoin (Char.ofNat k) = true
  | 0, _, hlt, _ => by omega
  | bound + 1, k, hlt, hall => by
    unfold allCharsBelowNoNonAsciiJoin at hall
    simp only [Bool.and_eq_true] at hall
    by_cases heq : k = bound
    · subst heq; exact hall.1
    · exact charHasNoNonAsciiJoin_of_below bound k (by omega) hall.2

private theorem char_ofNat_toNat_ascii (c : Char) (h : c.toNat < 0x80) :
    Char.ofNat c.toNat = c := by
  have hv : Nat.IsValidChar c.toNat := c.isValidChar_val
  unfold Char.ofNat Char.ofNatAux
  simp only [hv, ↓reduceDIte]
  cases c
  rfl

private theorem ascii_not_nonascii_grapheme_join (c : Char) (h : c.toNat < 0x80) :
    isHangulL c = false ∧
    isHangulLV c = false ∧
    isHangulV c = false ∧
    isHangulLVT c = false ∧
    isHangulT c = false ∧
    isGraphemeExtend c = false ∧
    isZWJ c = false ∧
    isGraphemePrepend c = false ∧
    isIndicConsonant c = false ∧
    isRegionalIndicator c = false ∧
    isExtendedPictographic c = false := by
  have hchk := charHasNoNonAsciiJoin_of_below 128 c.toNat h allCharsBelow_128
  rw [char_ofNat_toNat_ascii c h] at hchk
  unfold charHasNoNonAsciiJoin at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  exact ⟨hchk.1.1.1.1.1.1.1.1.1.1, hchk.1.1.1.1.1.1.1.1.1.2, hchk.1.1.1.1.1.1.1.1.2,
    hchk.1.1.1.1.1.1.1.2, hchk.1.1.1.1.1.1.2, hchk.1.1.1.1.1.2, hchk.1.1.1.1.2,
    hchk.1.1.1.2, hchk.1.1.2, hchk.1.2, hchk.2⟩

/-- Universal fast-path equivalence (`Summit-26`): `isGraphemeBoundaryAt` (with its `< 0x80` ASCII pair
    fast path) agrees identically with full GB3–GB13 `refIsGraphemeBoundaryFull` on every array and offset. -/
theorem isGraphemeBoundaryAt_eq_refFull (chars : Array Char) (idx : Nat) :
    isGraphemeBoundaryAt chars idx = refIsGraphemeBoundaryFull chars idx := by
  unfold isGraphemeBoundaryAt refIsGraphemeBoundaryFull
  by_cases hob : (idx == 0 || decide (chars.size ≤ idx)) = true
  · simp [hob]
  · simp only [hob, Bool.false_eq_true, ↓reduceIte]
    by_cases hcrlf : (chars[idx - 1]! == '\r' && chars[idx]! == '\n') = true
    · simp [hcrlf]
    · simp only [hcrlf, Bool.false_eq_true, ↓reduceIte]
      by_cases hascii : (decide ((chars[idx - 1]!).toNat < 0x80) && decide ((chars[idx]!).toNat < 0x80)) = true
      · simp only [hascii, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hascii
        have hp := ascii_not_nonascii_grapheme_join chars[idx - 1]! hascii.1
        have hc := ascii_not_nonascii_grapheme_join chars[idx]! hascii.2
        have hhangul : isHangulPairJoined chars[idx - 1]! chars[idx]! = false := by
          unfold isHangulPairJoined
          simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1]
        by_cases hctrl : (isGraphemeControl chars[idx - 1]! || isGraphemeControl chars[idx]!) = true
        · simp [hctrl]
        · simp [hctrl, hhangul, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
            hc.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1]
      · simp [hascii]

/-- Character-level reference specification of `composerTextRuns` (`Quorum Q6-5` word & newline splitting). -/
def refComposerTextRunsAux (style : TextStyle) (arr : Array Char) (idx : Nat) (word : String) :
    Nat → List InlineRun
  | 0 => if word.isEmpty then [] else [composerSynthRun style word]
  | fuel + 1 =>
    if idx ≥ arr.size then
      if word.isEmpty then [] else [composerSynthRun style word]
    else
      let ch := arr[idx]!
      if ch == '\n' then
        { (composerSynthRun style word) with hardBreakAfter := true } ::
          refComposerTextRunsAux style arr (idx + 1) "" fuel
      else
        let nextWord := word.push ch
        if ch == ' ' && isGraphemeBoundaryAt arr (idx + 1) then
          composerSynthRun style nextWord ::
            refComposerTextRunsAux style arr (idx + 1) "" fuel
        else
          refComposerTextRunsAux style arr (idx + 1) nextWord fuel

def refComposerTextRuns (style : TextStyle) (text : String) : List InlineRun :=
  let arr := text.toList.toArray
  refComposerTextRunsAux style arr 0 "" arr.size

theorem composerTextRuns_utf8_and_localWindow_equivalence :
    let samples := ["", "\n", "hello world\nsecond line", "ab \u0301cd ef",
      " \u0301", "a\r\nb\r\nc", "cafe\u0301 👨‍👩‍👧‍👦\n🇫🇷🇺🇸 end\n"]
    (samples.all fun s => composerTextRuns {} s == refComposerTextRuns {} s) = true ∧
    isGraphemeBoundaryAt "a\u07EBb".toList.toArray 1 = false ∧
    (({ text := "l0\nl1\ncafe\u0301 👨‍👩‍👧‍👦\nl3\nl4", cursorOffset := 19 } : ComposerBuffer).editKey?
      0xff08 0).map (·.text) = some "l0\nl1\ncafe\u0301 \nl3\nl4" ∧
    (({ text := "a\r\nb", cursorOffset := 2 } : ComposerBuffer).editKey?
      0xff08 0).map (·.text) = some "ab" ∧
    (({ text := "l0\nl1\nhello world\nl3\nl4", cursorOffset := 17 } : ComposerBuffer).editKey?
      0xff50 0).map (·.cursorOffset) = some 6 ∧
    (({ text := "l0\nl1\nhello world\nl3\nl4", cursorOffset := 8 } : ComposerBuffer).editKey?
      0xff57 0).map (·.cursorOffset) = some 17 := by
  decide

/-- Buggy space splitter that flushes on every `' '` even when followed by a combining mark (`" \u0301"`). -/
def buggyNaiveSpaceRunsAux (style : TextStyle) (arr : Array Char) (idx : Nat) (word : String) :
    Nat → List InlineRun
  | 0 => if word.isEmpty then [] else [composerSynthRun style word]
  | fuel + 1 =>
    if idx ≥ arr.size then
      if word.isEmpty then [] else [composerSynthRun style word]
    else
      let ch := arr[idx]!
      if ch == '\n' then
        { (composerSynthRun style word) with hardBreakAfter := true } ::
          buggyNaiveSpaceRunsAux style arr (idx + 1) "" fuel
      else
        let nextWord := word.push ch
        if ch == ' ' then
          composerSynthRun style nextWord ::
            buggyNaiveSpaceRunsAux style arr (idx + 1) "" fuel
        else
          buggyNaiveSpaceRunsAux style arr (idx + 1) nextWord fuel

def buggyNaiveSpaceRuns (style : TextStyle) (text : String) : List InlineRun :=
  let arr := text.toList.toArray
  buggyNaiveSpaceRunsAux style arr 0 "" arr.size

/-- Negative mutant witness (`W7-5`): splitting unconditionally on `' '` detaches `' '` from its
    combining acute mark `'\u0301'` in `"ab \u0301cd"`. -/
theorem mutant_w7_5_naive_space_split_and_1newline_window :
    buggyNaiveSpaceRuns {} "ab \u0301cd" != refComposerTextRuns {} "ab \u0301cd" ∧
    composerTextRuns {} "ab \u0301cd" = refComposerTextRuns {} "ab \u0301cd" := by
  decide

end LeanUI.Spec
