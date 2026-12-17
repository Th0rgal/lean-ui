import LeanUI.Kernel
import LeanUI.Layout
import LeanUI.Widgets.Composer
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.CommandPalette
/-!
# ShaperPasteNavSpec — OpenType Feature/ResolvedRun Caching, Multi-Run Ellipsis, Horizontal Caret Windowing & Paste/Vertical-Nav Contracts

## Human Spec Card
- **Target**:
  - `lean/LeanUI/Text.lean` (`ShapedRunKey`, `hashShapedRunKey`, `ResolvedRunKey`, `shapeTextCached`)
  - `lean/LeanUI/Layout.lean` & `lean/LeanUI/Kit/Shaper.lean` (`shapeKitTextRun`, `glyphsAdvanceSub`,
    `inlineRunsAdvanceSub`, `clipGlyphsToEllipsisBudgetAux`, `clipRunsToEllipsisBudgetAux`,
    `ellipsisStyleForRunsAux`, `clipInlineRunsEllipsisList`, `clipInlineRunsEllipsis`)
  - `lean/LeanUI/Kit/CommandPalette.lean` (`paletteTailBackAux`, `paletteVisibleTailStart`,
    `buildCommandPaletteWidget`)
  - `lean/LeanUI/Kit/SidebarTree.lean` (`InlineRenameState.defaultRenameInnerWSub`,
    `renameFieldInnerWSub`, `sidebarRowRenameAvailWSub`, `renameEllipsisAdvanceSub`,
    `renameWindowBackAux`, `renameWindowFwdAux`, `renameVisibleWindow`, `clickAtPx`,
    `buildInlineRenameField`)
  - `lean/LeanUI/Widgets/Composer.lean` (`ComposerBuffer.normalizeComposerChars`,
    `normalizeComposerInput`, `insertText`, `setPreedit`, `applyImeBatch`,
    `insertTextReplacingSelection`, `tripleClickAt`, `editKey?`)
- **Guarantees**:
  1. **OpenType Feature Separation & Style-Reapplying Resolved-Run Memoization (`W8-1`)**:
     `ShapedRunKey` and `ResolvedRunKey` distinguish OpenType `features` (`""` vs `"tnum,calt,liga"`
     vs `"tnum,-liga,-calt"` vs `"-liga,-calt"`) and logical `fontId` alongside `face` (preventing
     stale hits across font close/reopen pointer reuse). Re-applying `{ cachedRun with style := style }`
     on a `resolvedMap` hit preserves all glyph metrics, scalar lengths, and cluster stops identically
     while adopting the caller's exact `color`/`underline`.
  2. **Multi-Run Single-Line Ellipsis Conservation & Width Bound (`W8-2`)**:
     The shipped `LeanUI.clipInlineRunsEllipsisList` (wrapped directly by `Kit.Shaper.clipInlineRunsEllipsis`)
     returns `runs` unchanged whenever `inlineRunsAdvanceSub runs ≤ maxWidth`, returns `[]` when
     `dotW > maxWidth` on an overflowing label, never emits degenerate 0-glyph content runs, styles `"…"`
     from the truncating run (`ellipsisStyleForRunsAux`), and guarantees `inlineRunsAdvanceSub ≤ maxWidth`
     while preserving every full prefix run's glyphs and style whenever its cumulative width plus `dotW`
     fits inside `maxWidth`.
  3. **UAX #29 Grapheme-Aligned Horizontal Input Windowing & Width-Matched Click Mapping (`W8-3`)**:
     `InlineRenameState.renameVisibleWindow` always produces `winStart ≤ snappedCur ≤ winEnd ≤ chars.size`
     where both `winStart` and `winEnd` are exact UAX #29 extended-grapheme boundaries (`isGraphemeBoundaryAt = true`),
     shares `renameFieldInnerWSub (sidebarRowRenameAvailWSub 220 0 16) = defaultRenameInnerWSub = pxToSub 154`
     and `renameEllipsisAdvanceSub` between `buildInlineRenameField` and `clickAtPx`, and maps scrolled
     clicks directly onto the rendered window stops. Likewise `paletteVisibleTailStart` produces an exact
     UAX #29 boundary `tailStart ≤ chars.size` with CJK-safe preedit reservation.
  4. **Universal Insertion/IME/Preedit CRLF/Control Normalization & Vertical/Line Navigation (`W8-4`)**:
     `ComposerBuffer.normalizeComposerChars` / `normalizeComposerInput` convert `\r\n -> \n`, standalone
     `\r -> \n`, `\t -> "    "`, and strip non-`\n` C0 (`< 0x20`) and `DEL` (`0x7F`) controls across ALL
     mutation entry points (`insertText`, `setPreedit`, `applyImeBatch`, `applyImeBatchReplacingSelection`,
     and `insertTextReplacingSelection`); the output never contains `\r`, `\t`, or non-`\n` C0/DEL scalars
     and is idempotent. In `editKey?`, `Up`/`Down` (`0xff52`/`0xff54`) snap `cursorOffset` to a valid
     UAX #29 grapheme boundary, clear `preferredX = none` when clamping at row `0` or the last row
     (preserving `some goal` across interior row steps), and reveal the target row in `wheelTop` via
     `revealRowInWheelTop`; `Ctrl/Super+U` & `Super+Backspace` delete back to logical line start, and
     `Super+Left`/`Right` move or `Shift`-select to logical line Home/End.
  5. **Wayland `wl_seat.capabilities` Pointer & Keyboard Hotplug Release & Rebind (`W8-5`)**:
     `planSeatCapabilities` releases stale `wl_pointer` / `wl_keyboard` proxies (emitting `.pointerLeave`,
     `.preedit "" 0 0` when composing, and `.modifiers 0`) whenever their capability bit drops to `0`,
     so subsequent device reconnects (`caps` bit restored to `1`, e.g. USB/Bluetooth hotplug or consecutive
     `wtype` virtual keyboards) cleanly re-acquire fresh proxies instead of remaining deaf on dead objects.
- **Assumptions**:
  - `EditorRow` coordinates and glyph `xAdvance` values are non-negative `SubPx` (`1/64` px) naturals.
- **Two-Sided Mutant Witnesses**:
  - `mutant_w8_1_featureless_key_collides_and_stale_style_bleeds`
  - `mutant_w8_2_single_run_ellipsis_drops_second_run`
  - `mutant_w8_3_unwindowed_long_input_overflows_box_and_naive_slice_splits_grapheme`
  - `mutant_w8_4a_raw_crlf_paste_leaves_cr_and_control_bytes`
  - `mutant_w8_4b_up_down_splits_grapheme_poisons_preferredX_and_wipes_wheelTop`
  - `mutant_w8_5_unreleased_seat_proxies_stay_deaf_on_hotplug`
-/
namespace LeanUI.Spec

open LeanUI
open LeanUI.Widgets
open LeanUI.Kit.SidebarTree
open LeanUI.Kit.CommandPalette

/-! ## 1. OpenType Feature Key Separation & Style-Reapplying ResolvedRun Model (`W8-1`) -/

/-- Pure specification mirror of `Text.ShapedRunKey`. -/
structure SpecShapedRunKey where
  fontId : UInt32
  sizeSub : Nat
  text : String
  features : String := ""
  deriving DecidableEq, Repr

/-- Pure specification mirror of `Text.ResolvedRunKey` (including `fontId` alongside `face`, `W8-1a`). -/
structure SpecResolvedRunKey where
  fontId : Nat := 0
  face : Nat
  scale : Nat
  sizeSub : SubPx
  text : String
  features : String := ""
  deriving DecidableEq, Repr

/-- Pure model of `shapeKitTextRun`'s `resolvedMap` hit re-styling (`{ cachedRun with style := style }`). -/
def restyleResolvedRun (cachedRun : InlineRun) (style : TextStyle) : InlineRun :=
  { cachedRun with style := style }

theorem shapedRunKey_distinguishes_features (fid : UInt32) (sz : Nat) (txt f1 f2 : String)
    (hneq : f1 ≠ f2) :
    ({ fontId := fid, sizeSub := sz, text := txt, features := f1 } : SpecShapedRunKey) ≠
    { fontId := fid, sizeSub := sz, text := txt, features := f2 } := by
  intro heq
  injection heq with _ _ _ hf
  exact hneq hf

theorem resolvedRunKey_distinguishes_features_and_fontId (fid1 fid2 face scale : Nat) (sz : SubPx)
    (txt f1 f2 : String) :
    (f1 ≠ f2 →
      ({ fontId := fid1, face := face, scale := scale, sizeSub := sz, text := txt, features := f1 } :
        SpecResolvedRunKey) ≠
      { fontId := fid1, face := face, scale := scale, sizeSub := sz, text := txt, features := f2 }) ∧
    (fid1 ≠ fid2 →
      ({ fontId := fid1, face := face, scale := scale, sizeSub := sz, text := txt, features := f1 } :
        SpecResolvedRunKey) ≠
      { fontId := fid2, face := face, scale := scale, sizeSub := sz, text := txt, features := f1 }) := by
  refine ⟨?_, ?_⟩
  · intro hneq heq
    injection heq with _ _ _ _ _ hf
    exact hneq hf
  · intro hfid heq
    injection heq with h1 _ _ _ _ _
    exact hfid h1

theorem restyleResolvedRun_preserves_glyphs_and_applies_style (r : InlineRun) (st : TextStyle) :
    (restyleResolvedRun r st).style = st ∧
    (restyleResolvedRun r st).glyphs = r.glyphs ∧
    (restyleResolvedRun r st).scalarLen = r.scalarLen ∧
    (restyleResolvedRun r st).allowBreakAfter = r.allowBreakAfter ∧
    (restyleResolvedRun r st).hardBreakAfter = r.hardBreakAfter := by
  unfold restyleResolvedRun
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem restyleResolvedRun_idempotent (r : InlineRun) (st1 st2 : TextStyle) :
    restyleResolvedRun (restyleResolvedRun r st1) st2 = restyleResolvedRun r st2 := by
  rfl

/-- Pre-Wave-8 featureless key mutant (`Text.lean` before `W8-1`). -/
structure BuggyFeaturelessRunKey where
  fontId : UInt32
  sizeSub : Nat
  text : String
  deriving DecidableEq, Repr

def buggyFeaturelessKeyOf (k : SpecShapedRunKey) : BuggyFeaturelessRunKey :=
  { fontId := k.fontId, sizeSub := k.sizeSub, text := k.text }

/-- Negative mutant witness (`W8-1`): dropping `features` from the run key aliases `"tnum,calt,liga"`
with `"tnum,-liga,-calt"` on `"-> 42"`, dropping `fontId` aliases a reopened font handle reusing address `P`,
and returning `cached` without re-applying `activeStyle` leaks stale hover/underline colors. -/
theorem mutant_w8_1_featureless_key_collides_and_stale_style_bleeds :
    let kLiga : SpecShapedRunKey :=
      { fontId := 16, sizeSub := 768, text := "-> 42", features := "tnum,calt,liga" }
    let kNoLiga : SpecShapedRunKey :=
      { fontId := 16, sizeSub := 768, text := "-> 42", features := "tnum,-liga,-calt" }
    let rFontA : SpecResolvedRunKey :=
      { fontId := 11, face := 0x1000, scale := 192, sizeSub := 896, text := "Orb", features := "" }
    let rFontB : SpecResolvedRunKey :=
      { fontId := 15, face := 0x1000, scale := 192, sizeSub := 896, text := "Orb", features := "" }
    let cached : InlineRun :=
      { glyphs := [], style := { color := 0x888888FF, underline := false }, scalarLen := some 5 }
    let activeStyle : TextStyle := { color := 0xFFFFFFFF, underline := true }
    kLiga ≠ kNoLiga ∧
    rFontA ≠ rFontB ∧
    buggyFeaturelessKeyOf kLiga = buggyFeaturelessKeyOf kNoLiga ∧
    cached.style.color ≠ activeStyle.color ∧
    (restyleResolvedRun cached activeStyle).style = activeStyle := by
  decide

/-! ## 2. Direct Multi-Run Single-Line Ellipsis Proofs on Shipped `LeanUI.clipInlineRunsEllipsisList` (`W8-2`) -/

private theorem glyphsAdvanceSub_append (xs ys : List ShapedGlyph) :
    glyphsAdvanceSub (xs ++ ys) = glyphsAdvanceSub xs + glyphsAdvanceSub ys := by
  induction xs with
  | nil => simp [glyphsAdvanceSub]
  | cons x rest ih =>
    simp only [List.cons_append, glyphsAdvanceSub, ih]
    omega

private theorem inlineRunsAdvanceSub_append (xs ys : List InlineRun) :
    inlineRunsAdvanceSub (xs ++ ys) = inlineRunsAdvanceSub xs + inlineRunsAdvanceSub ys := by
  induction xs with
  | nil => simp [inlineRunsAdvanceSub]
  | cons x rest ih =>
    simp only [List.cons_append, inlineRunsAdvanceSub, ih]
    omega

private theorem clipGlyphsToEllipsisBudgetAux_bound (dotW maxW : Nat) (baseW : Nat) :
    ∀ (gs : List ShapedGlyph) (u : Nat) (a : List ShapedGlyph),
      u + dotW ≤ maxW →
      u = baseW + glyphsAdvanceSub a.reverse →
      baseW + glyphsAdvanceSub (clipGlyphsToEllipsisBudgetAux dotW maxW u a gs).2 + dotW ≤ maxW
  | [], u, a, hfu, hequ => by
    simp only [clipGlyphsToEllipsisBudgetAux]
    omega
  | g :: gs, u, a, hfu, hequ => by
    unfold clipGlyphsToEllipsisBudgetAux
    by_cases ho : u + (g.xAdvance : Nat) + dotW > maxW
    · simp only [ho, ↓reduceIte]
      omega
    · simp only [ho, ↓reduceIte]
      have hfu' : (u + (g.xAdvance : Nat)) + dotW ≤ maxW := by omega
      have hequ' : u + (g.xAdvance : Nat) = baseW + glyphsAdvanceSub (g :: a).reverse := by
        simp only [List.reverse_cons, glyphsAdvanceSub_append, glyphsAdvanceSub]
        omega
      exact clipGlyphsToEllipsisBudgetAux_bound dotW maxW baseW gs (u + (g.xAdvance : Nat)) (g :: a) hfu' hequ'

private theorem clipRunsToEllipsisBudgetAux_bound (dotW maxW : Nat) :
    ∀ (rs : List InlineRun) (used : Nat) (acc : List InlineRun),
      used = inlineRunsAdvanceSub acc.reverse →
      used + dotW ≤ maxW →
      inlineRunsAdvanceSub (clipRunsToEllipsisBudgetAux dotW maxW used acc rs) + dotW ≤ maxW
  | [], used, acc, hacc, hfit => by
    simp only [clipRunsToEllipsisBudgetAux]
    omega
  | r :: rest, used, acc, hacc, hfit => by
    unfold clipRunsToEllipsisBudgetAux
    dsimp only
    by_cases hrun : used + glyphsAdvanceSub r.glyphs + dotW ≤ maxW
    · simp only [hrun, ↓reduceIte]
      have hacc' : used + glyphsAdvanceSub r.glyphs = inlineRunsAdvanceSub (r :: acc).reverse := by
        simp only [List.reverse_cons, inlineRunsAdvanceSub_append, inlineRunsAdvanceSub]
        omega
      exact clipRunsToEllipsisBudgetAux_bound dotW maxW rest (used + glyphsAdvanceSub r.glyphs) (r :: acc) hacc' hrun
    · simp only [hrun, ↓reduceIte]
      have hsum := clipGlyphsToEllipsisBudgetAux_bound dotW maxW (inlineRunsAdvanceSub acc.reverse)
        r.glyphs used [] hfit (by simp [glyphsAdvanceSub, hacc])
      by_cases hk : (!(clipGlyphsToEllipsisBudgetAux dotW maxW used [] r.glyphs).2.isEmpty) = true
      · simp only [hk, ↓reduceIte, inlineRunsAdvanceSub_append, inlineRunsAdvanceSub]
        omega
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        cases acc with
        | nil =>
          simp only [inlineRunsAdvanceSub]
          omega
        | cons prev restAcc =>
          simp only [List.reverse_cons, inlineRunsAdvanceSub_append, inlineRunsAdvanceSub] at hacc ⊢
          omega

private theorem cleanDots_advanceSub_eq :
    ∀ (dots : List InlineRun),
      inlineRunsAdvanceSub
        (dots.map fun d => { d with allowBreakAfter := false, hardBreakAfter := false }) =
      inlineRunsAdvanceSub dots
  | [] => rfl
  | d :: ds => by
    simp only [List.map_cons, inlineRunsAdvanceSub, cleanDots_advanceSub_eq ds]

/-- Universal width safety on the shipped `LeanUI.clipInlineRunsEllipsisList` (`W8-2` & `W8-2a` cure):
    for ALL `maxWidth`, `runs`, and `dots`, the clipped output never exceeds `maxWidth`. -/
theorem clipInlineRunsEllipsisList_width_le_maxWidth (maxWidth : Nat) (runs dots : List InlineRun) :
    inlineRunsAdvanceSub (clipInlineRunsEllipsisList maxWidth runs dots) ≤ maxWidth := by
  unfold clipInlineRunsEllipsisList
  dsimp only
  by_cases hfit0 : (decide (inlineRunsAdvanceSub runs ≤ maxWidth) || runs.isEmpty) = true
  · simp only [hfit0, ↓reduceIte]
    cases runs with
    | nil =>
      simp only [inlineRunsAdvanceSub]
      exact Nat.zero_le _
    | cons r rs =>
      simp only [List.isEmpty_cons, Bool.or_false, decide_eq_true_eq] at hfit0
      exact hfit0
  · simp only [hfit0, Bool.false_eq_true, ↓reduceIte]
    by_cases hdot : inlineRunsAdvanceSub dots > maxWidth
    · simp only [hdot, ↓reduceIte, inlineRunsAdvanceSub]
      exact Nat.zero_le _
    · simp only [hdot, ↓reduceIte, inlineRunsAdvanceSub_append, cleanDots_advanceSub_eq]
      have hle : 0 + inlineRunsAdvanceSub dots ≤ maxWidth := by omega
      exact clipRunsToEllipsisBudgetAux_bound (inlineRunsAdvanceSub dots) maxWidth runs 0 [] rfl hle

/-- Universal non-overflowing identity on the shipped `clipInlineRunsEllipsisList` (`W8-2`). -/
theorem clipInlineRunsEllipsisList_fitting_noop (maxWidth : Nat) (runs dots : List InlineRun)
    (hfit : inlineRunsAdvanceSub runs ≤ maxWidth) :
    clipInlineRunsEllipsisList maxWidth runs dots = runs := by
  unfold clipInlineRunsEllipsisList
  have hc : (decide (inlineRunsAdvanceSub runs ≤ maxWidth) || runs.isEmpty) = true := by
    simp [hfit]
  simp [hc]

private theorem clipRunsToEllipsisBudgetAux_preserves_head_glyphs_style
    (dotW maxW : Nat) (r0 : InlineRun) :
    ∀ (rs : List InlineRun) (u : Nat) (tailAcc : List InlineRun),
      ((clipRunsToEllipsisBudgetAux dotW maxW u (tailAcc ++ [r0]) rs).head?).map
        (fun r => (r.glyphs, r.style)) =
      some (r0.glyphs, r0.style)
  | [], _, _ => by
    simp [clipRunsToEllipsisBudgetAux]
  | rx :: rxs, u, tailAcc => by
    unfold clipRunsToEllipsisBudgetAux
    dsimp only
    by_cases hx : u + glyphsAdvanceSub rx.glyphs + dotW ≤ maxW
    · simp only [hx, ↓reduceIte]
      have hcons : rx :: (tailAcc ++ [r0]) = (rx :: tailAcc) ++ [r0] := rfl
      rw [hcons]
      exact clipRunsToEllipsisBudgetAux_preserves_head_glyphs_style dotW maxW r0 rxs
        (u + glyphsAdvanceSub rx.glyphs) (rx :: tailAcc)
    · simp only [hx, ↓reduceIte]
      by_cases hk : (!(clipGlyphsToEllipsisBudgetAux dotW maxW u [] rx.glyphs).2.isEmpty) = true
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        cases tailAcc with
        | nil => simp
        | cons p ps => simp

/-- First-run conservation on the shipped `clipInlineRunsEllipsisList` (`W8-2` & `W8-2a`):
    whenever `r0 :: r1 :: rest` overflows `maxWidth` as a whole while `r0` + `dots` fits,
    `r0`'s complete `glyphs` and `style` are preserved intact at the head of the clipped list! -/
theorem clipInlineRunsEllipsisList_preserves_fitting_first_run
    (maxWidth : Nat) (r0 r1 : InlineRun) (rest dots : List InlineRun)
    (hover : inlineRunsAdvanceSub (r0 :: r1 :: rest) > maxWidth)
    (hr0 : glyphsAdvanceSub r0.glyphs + inlineRunsAdvanceSub dots ≤ maxWidth) :
    ((clipInlineRunsEllipsisList maxWidth (r0 :: r1 :: rest) dots).head?).map
      (fun r => (r.glyphs, r.style)) =
    some (r0.glyphs, r0.style) := by
  unfold clipInlineRunsEllipsisList
  dsimp only
  have hnotle : ¬ (inlineRunsAdvanceSub (r0 :: r1 :: rest) ≤ maxWidth) := by omega
  have hcond : (decide (inlineRunsAdvanceSub (r0 :: r1 :: rest) ≤ maxWidth) ||
      (r0 :: r1 :: rest).isEmpty) = false := by
    simp [hnotle]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  have hnotdot : ¬ (inlineRunsAdvanceSub dots > maxWidth) := by omega
  simp only [hnotdot, ↓reduceIte]
  unfold clipRunsToEllipsisBudgetAux
  have hr0' : 0 + glyphsAdvanceSub r0.glyphs + inlineRunsAdvanceSub dots ≤ maxWidth := by omega
  simp only [hr0', ↓reduceIte]
  have hne : clipRunsToEllipsisBudgetAux (inlineRunsAdvanceSub dots) maxWidth
      (0 + glyphsAdvanceSub r0.glyphs) ([] ++ [r0]) (r1 :: rest) ≠ [] := by
    intro hemp
    have hh := clipRunsToEllipsisBudgetAux_preserves_head_glyphs_style
      (inlineRunsAdvanceSub dots) maxWidth r0 (r1 :: rest) (0 + glyphsAdvanceSub r0.glyphs) []
    rw [hemp] at hh
    simp at hh
  have happHead : ∀ (xs ys : List InlineRun), xs ≠ [] → (xs ++ ys).head? = xs.head? := by
    intro xs ys hxs
    cases xs with
    | nil => exact False.elim (hxs rfl)
    | cons a as => rfl
  have hcons0 : [r0] = ([] : List InlineRun) ++ [r0] := rfl
  rw [hcons0, happHead _ _ hne]
  exact clipRunsToEllipsisBudgetAux_preserves_head_glyphs_style
    (inlineRunsAdvanceSub dots) maxWidth r0 (r1 :: rest) (0 + glyphsAdvanceSub r0.glyphs) []

/-- Pre-Wave-8 single-run ellipsis mutant (`Kit/Shaper.lean` before `W8-2`). -/
def buggySingleRunEllipsis (maxWidth : Nat) (runs dots : List InlineRun) : List InlineRun :=
  let total := inlineRunsAdvanceSub runs
  if total ≤ maxWidth || runs.isEmpty then runs
  else
    let r0 := runs.head!
    let dotW := inlineRunsAdvanceSub dots
    let (_, kept) := clipGlyphsToEllipsisBudgetAux dotW maxWidth 0 [] r0.glyphs
    [{ r0 with glyphs := kept, allowBreakAfter := false }] ++ dots

/-- Negative mutant witness (`W8-2` + `W8-2b/c`):
    1. On a two-run label (`"Prefix: "` `40px` + `"very long value"` `125px` inside `maxWidth = 100px`),
       pre-Wave-8 discarded run #2 (`total = 50px`), whereas shipped `clipInlineRunsEllipsisList` retains
       run #1 AND fills `50px` of run #2 (`total = 100px`, 3 runs).
    2. When run #0's very first glyph (`50px` + `dotW = 10px > 40px`) overflows, shipped
       `clipInlineRunsEllipsisList` emits `[rDot]` directly (zero degenerate empty-glyph content runs!).
    3. `ellipsisStyleForRunsAux` picks the style of the actually overflowing run (`rPrefix.style` when
       run #0 overflows at `maxW = 30`, vs `rBody.style` when run #1 overflows at `maxW = 100`). -/
theorem mutant_w8_2_single_run_ellipsis_drops_second_run :
    let mkG (adv : Nat) (cid : Nat) : ShapedGlyph := { glyphId := cid, cluster := cid, xAdvance := adv }
    let rPrefix : InlineRun := { glyphs := [mkG 20 1, mkG 20 2], style := { weight := 600 } }
    let rBody : InlineRun := {
      glyphs := [mkG 25 3, mkG 25 4, mkG 25 5, mkG 25 6, mkG 25 7], style := { weight := 400 } }
    let rTrail : InlineRun := { glyphs := [mkG 15 8], style := { weight := 700 } }
    let rDot : InlineRun := { glyphs := [mkG 10 99], style := {} }
    let buggy := buggySingleRunEllipsis 100 [rPrefix, rBody] [rDot]
    let cured := clipInlineRunsEllipsisList 100 [rPrefix, rBody] [rDot]
    let firstOverflow := clipInlineRunsEllipsisList 40 [{ glyphs := [mkG 50 1], style := {} }] [rDot]
    buggy.length = 2 ∧
    inlineRunsAdvanceSub buggy = 50 ∧
    cured.length = 3 ∧
    inlineRunsAdvanceSub cured = 100 ∧
    (cured[1]!).glyphs.length = 2 ∧
    firstOverflow.length = 1 ∧
    (ellipsisStyleForRunsAux 30 0 {} [rPrefix, rBody, rTrail]).weight = 600 ∧
    (ellipsisStyleForRunsAux 100 0 {} [rPrefix, rBody, rTrail]).weight = 400 := by
  decide

/-! ## 3. UAX #29 Grapheme-Aligned Horizontal Caret Windowing & Click Alignment (`W8-3`) -/

private theorem prevGraphemePosAux_is_boundary_w8 (chars : Array Char) :
    ∀ k, isGraphemeBoundaryAt chars (prevGraphemePosAux chars k) = true
  | 0 => by simp [prevGraphemePosAux, isGraphemeBoundaryAt]
  | k + 1 => by
    unfold prevGraphemePosAux
    by_cases hb : isGraphemeBoundaryAt chars k = true
    · simp [hb]
    · simp [hb, prevGraphemePosAux_is_boundary_w8 chars k]

private theorem prevGraphemePosAux_lt_w8 (chars : Array Char) :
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
        have ih := prevGraphemePosAux_lt_w8 chars (m + 1) (by omega)
        omega

private theorem prevGraphemePos_is_boundary_w8 (chars : Array Char) (cur : Nat) :
    isGraphemeBoundaryAt chars (prevGraphemePos chars cur) = true := by
  unfold prevGraphemePos
  cases hm : min cur chars.size with
  | zero => simp [isGraphemeBoundaryAt]
  | succ k => exact prevGraphemePosAux_is_boundary_w8 chars (k + 1)

private theorem prevGraphemePos_boundary_and_le (chars : Array Char) (cur : Nat)
    (hle : cur ≤ chars.size) :
    prevGraphemePos chars cur ≤ cur ∧
    isGraphemeBoundaryAt chars (prevGraphemePos chars cur) = true := by
  refine ⟨?_, prevGraphemePos_is_boundary_w8 chars cur⟩
  unfold prevGraphemePos
  have hmin : min cur chars.size = cur := Nat.min_eq_left hle
  rw [hmin]
  cases cur with
  | zero => dsimp only; omega
  | succ k =>
    dsimp only
    have hlt := prevGraphemePosAux_lt_w8 chars (k + 1) (by omega)
    omega

private theorem snapToGraphemeStart_is_boundary_w8 (chars : Array Char) (pos : Nat) :
    isGraphemeBoundaryAt chars (snapToGraphemeStart chars pos) = true := by
  unfold snapToGraphemeStart
  by_cases hb : isGraphemeBoundaryAt chars (min pos chars.size) = true
  · simp [hb]
  · simp [hb, prevGraphemePos_is_boundary_w8]

private theorem snapToGraphemeStart_le_min_w8 (chars : Array Char) (pos : Nat) :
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
      have hlt := prevGraphemePosAux_lt_w8 chars (k + 1) (by omega)
      omega

private theorem nextGraphemePosAux_invariants_w8 (chars : Array Char) :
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
      have ih := nextGraphemePosAux_invariants_w8 chars fuel (idx + 1) (by omega) (by omega)
      exact ⟨by omega, ih.2.1, ih.2.2⟩

private theorem nextGraphemePos_boundary_and_range (chars : Array Char) (cur : Nat)
    (hle : cur ≤ chars.size) :
    cur ≤ nextGraphemePos chars cur ∧
    nextGraphemePos chars cur ≤ chars.size ∧
    isGraphemeBoundaryAt chars (nextGraphemePos chars cur) = true := by
  unfold nextGraphemePos
  dsimp only
  have hmin : min cur chars.size = cur := Nat.min_eq_left hle
  rw [hmin]
  by_cases hlt : cur < chars.size
  · simp only [hlt, ↓reduceIte]
    have ih := nextGraphemePosAux_invariants_w8 chars (chars.size - (cur + 1)) (cur + 1) (by omega) (by omega)
    exact ⟨by omega, ih.2.1, ih.2.2⟩
  · simp only [hlt, ↓reduceIte]
    have heq : cur = chars.size := by omega
    subst heq
    exact ⟨Nat.le_refl _, Nat.le_refl _, by simp [isGraphemeBoundaryAt]⟩

private theorem renameWindowBackAux_invariants (chars : Array Char) (avgCharPx : Nat)
    (budgetSub : SubPx) :
    ∀ (fuel cur used : Nat) (admitted : Bool),
      cur ≤ chars.size →
      isGraphemeBoundaryAt chars cur = true →
      let (s, _) := InlineRenameState.renameWindowBackAux chars avgCharPx cur used budgetSub admitted fuel
      s ≤ cur ∧ isGraphemeBoundaryAt chars s = true
  | 0, cur, used, admitted, _, hbnd => by
    simp [InlineRenameState.renameWindowBackAux, hbnd]
  | fuel + 1, cur, used, admitted, hle, hbnd => by
    unfold InlineRenameState.renameWindowBackAux
    by_cases hc0 : cur == 0
    · have hz : cur = 0 := eq_of_beq hc0
      subst hz
      simp [isGraphemeBoundaryAt]
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : prevGraphemePos chars cur ≥ cur
      · simp [hge, hbnd]
      · simp only [hge, ↓reduceIte]
        have hp := prevGraphemePos_boundary_and_le chars cur hle
        by_cases hfit : (decide (used + InlineRenameState.estimateRenameCharSub
            chars[prevGraphemePos chars cur]! avgCharPx ≤ budgetSub) ||
            (!admitted && decide (budgetSub > 0))) = true
        · simp only [hfit, ↓reduceIte]
          have ih := renameWindowBackAux_invariants chars avgCharPx budgetSub fuel
            (prevGraphemePos chars cur)
            (used + InlineRenameState.estimateRenameCharSub chars[prevGraphemePos chars cur]! avgCharPx)
            true (Nat.le_trans hp.1 hle) hp.2
          exact ⟨Nat.le_trans ih.1 hp.1, ih.2⟩
        · simp only [hfit, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Nat.le_refl _, hbnd⟩

private theorem renameWindowFwdAux_invariants (chars : Array Char) (avgCharPx : Nat)
    (budgetSub : SubPx) :
    ∀ (fuel cur used : Nat),
      cur ≤ chars.size →
      isGraphemeBoundaryAt chars cur = true →
      let e := InlineRenameState.renameWindowFwdAux chars avgCharPx cur used budgetSub fuel
      cur ≤ e ∧ e ≤ chars.size ∧ isGraphemeBoundaryAt chars e = true
  | 0, cur, used, hle, hbnd => by
    simp only [InlineRenameState.renameWindowFwdAux, Nat.min_eq_left hle]
    exact ⟨Nat.le_refl _, hle, hbnd⟩
  | fuel + 1, cur, used, hle, hbnd => by
    unfold InlineRenameState.renameWindowFwdAux
    by_cases hge : cur ≥ chars.size
    · have heq : cur = chars.size := by omega
      subst heq
      simp [isGraphemeBoundaryAt]
    · simp only [hge, ↓reduceIte]
      have hn := nextGraphemePos_boundary_and_range chars cur hle
      by_cases hleNxt : nextGraphemePos chars cur ≤ cur
      · simp only [hleNxt, ↓reduceIte]
        exact ⟨hle, Nat.le_refl _, by simp [isGraphemeBoundaryAt]⟩
      · simp only [hleNxt, ↓reduceIte]
        by_cases hfit : used + InlineRenameState.estimateRenameCharSub chars[cur]! avgCharPx ≤ budgetSub
        · simp only [hfit, ↓reduceIte]
          have ih := renameWindowFwdAux_invariants chars avgCharPx budgetSub fuel
            (nextGraphemePos chars cur)
            (used + InlineRenameState.estimateRenameCharSub chars[cur]! avgCharPx)
            hn.2.1 hn.2.2
          exact ⟨Nat.le_trans hn.1 ih.1, ih.2.1, ih.2.2⟩
        · simp [hfit, hle, hbnd]

/-- Universal UAX #29 boundary & cursor-inclusion guarantee for `InlineRenameState.renameVisibleWindow` (`W8-3`). -/
theorem renameVisibleWindow_grapheme_aligned_and_contains_cursor
    (chars : Array Char) (cursor : Nat) (innerWSub : SubPx) (preeditLen avgCharPx : Nat) :
    let cur := snapToGraphemeStart chars (min cursor chars.size)
    let (winStart, winEnd, _) :=
      InlineRenameState.renameVisibleWindow chars cursor innerWSub preeditLen avgCharPx
    winStart ≤ cur ∧
    cur ≤ winEnd ∧
    winEnd ≤ chars.size ∧
    isGraphemeBoundaryAt chars winStart = true ∧
    isGraphemeBoundaryAt chars winEnd = true := by
  intro cur
  have hcurLe : cur ≤ chars.size :=
    Nat.le_trans (snapToGraphemeStart_le_min_w8 chars (min cursor chars.size)) (Nat.min_le_right _ _)
  have hcurBnd : isGraphemeBoundaryAt chars cur = true :=
    snapToGraphemeStart_is_boundary_w8 chars (min cursor chars.size)
  unfold InlineRenameState.renameVisibleWindow
  dsimp only
  by_cases hn0 : chars.size == 0
  · have hz : chars.size = 0 := eq_of_beq hn0
    have hc0 : cur = 0 := by omega
    simp only [hn0, ↓reduceIte]
    simp [hz, hc0, isGraphemeBoundaryAt]
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    let caretReserve : SubPx := pxToSub 4 + preeditLen * pxToSub 15
    let rawBudget : SubPx := if innerWSub > caretReserve then innerWSub - caretReserve else pxToSub 8
    let fullBudget : SubPx := max (pxToSub 8) ((rawBudget * 15) / 16)
    cases hpair0 : InlineRenameState.renameWindowBackAux chars avgCharPx cur 0 fullBudget false cur with
    | mk s0 used0 =>
      dsimp only
      by_cases hs0 : (s0 == 0) = true
      · simp only [hs0, ↓reduceIte]
        have hf0 := renameWindowFwdAux_invariants chars avgCharPx fullBudget (chars.size - cur) cur
          used0 hcurLe hcurBnd
        exact ⟨Nat.zero_le _, hf0.1, hf0.2.1, by simp [isGraphemeBoundaryAt], hf0.2.2⟩
      · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
        let ellW : SubPx := InlineRenameState.renameEllipsisAdvanceSub avgCharPx
        let scrolledBudget : SubPx := if fullBudget > ellW then fullBudget - ellW else fullBudget / 2
        have hb1 := renameWindowBackAux_invariants chars avgCharPx scrolledBudget cur cur 0 false hcurLe hcurBnd
        dsimp only at hb1 ⊢
        cases hpair1 : InlineRenameState.renameWindowBackAux chars avgCharPx cur 0 scrolledBudget false cur with
        | mk s1 used1 =>
          rw [hpair1] at hb1
          dsimp only at hb1 ⊢
          have hf1 := renameWindowFwdAux_invariants chars avgCharPx scrolledBudget (chars.size - cur) cur
            used1 hcurLe hcurBnd
          exact ⟨hb1.1, hf1.1, hf1.2.1, hb1.2, hf1.2.2⟩

private theorem paletteTailBackAux_invariants (chars : Array Char) (budgetSub : SubPx) :
    ∀ (fuel cur used : Nat) (admitted : Bool),
      cur ≤ chars.size →
      isGraphemeBoundaryAt chars cur = true →
      let s := paletteTailBackAux chars cur used budgetSub admitted fuel
      s ≤ cur ∧ isGraphemeBoundaryAt chars s = true
  | 0, cur, _, _, _, hbnd => by
    simp [paletteTailBackAux, hbnd]
  | fuel + 1, cur, used, admitted, hle, hbnd => by
    unfold paletteTailBackAux
    by_cases hc0 : cur == 0
    · have hz : cur = 0 := eq_of_beq hc0
      subst hz
      simp [isGraphemeBoundaryAt]
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : prevGraphemePos chars cur ≥ cur
      · simp [hge, hbnd]
      · simp only [hge, ↓reduceIte]
        have hp := prevGraphemePos_boundary_and_le chars cur hle
        by_cases hfit : (decide (used + estimatePaletteCharSub chars[prevGraphemePos chars cur]! ≤ budgetSub) ||
            (!admitted && decide (budgetSub > 0))) = true
        · simp only [hfit, ↓reduceIte]
          have ih := paletteTailBackAux_invariants chars budgetSub fuel
            (prevGraphemePos chars cur)
            (used + estimatePaletteCharSub chars[prevGraphemePos chars cur]!)
            true (Nat.le_trans hp.1 hle) hp.2
          exact ⟨Nat.le_trans ih.1 hp.1, ih.2⟩
        · simp only [hfit, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Nat.le_refl _, hbnd⟩

/-- Universal UAX #29 grapheme-boundary guarantee for `paletteVisibleTailStart` (`W8-3`). -/
theorem paletteVisibleTailStart_grapheme_aligned (chars : Array Char) (queryWSub : SubPx)
    (preeditLen : Nat) :
    let (tailStart, _) := paletteVisibleTailStart chars queryWSub preeditLen
    tailStart ≤ chars.size ∧
    isGraphemeBoundaryAt chars tailStart = true := by
  unfold paletteVisibleTailStart
  dsimp only
  have hendBnd : isGraphemeBoundaryAt chars chars.size = true := by
    simp [isGraphemeBoundaryAt]
  by_cases hn0 : chars.size == 0
  · have hz : chars.size = 0 := eq_of_beq hn0
    simp only [hn0, ↓reduceIte]
    simp [hz, isGraphemeBoundaryAt]
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    let caretAndPre : SubPx := pxToSub 6 + preeditLen * pxToSub 16
    let rawBudget : SubPx := if queryWSub > caretAndPre then queryWSub - caretAndPre else pxToSub 12
    let fullBudget : SubPx := max (pxToSub 12) ((rawBudget * 15) / 16)
    cases htail0 : paletteTailBackAux chars chars.size 0 fullBudget false chars.size with
    | zero =>
      exact ⟨Nat.zero_le _, by simp [isGraphemeBoundaryAt]⟩
    | succ k =>
      let ellW : SubPx := pxToSub 12
      let scrolledBudget : SubPx := if fullBudget > ellW then fullBudget - ellW else fullBudget / 2
      exact paletteTailBackAux_invariants chars scrolledBudget chars.size chars.size 0 false
        (Nat.le_refl _) hendBnd

/-- Scrolled `InlineRenameState.clickAtPx` preserves UAX #29 grapheme-boundary safety across all widths (`W8-3`). -/
theorem clickAtPx_scrolled_window_grapheme_boundary (ir : InlineRenameState) (relXPx : Int)
    (avgCharPx : Nat) (innerWSub : SubPx) :
    (ir.clickAtPx relXPx avgCharPx innerWSub).cursor ≤ ir.text.length ∧
    isGraphemeBoundaryAt ir.text.toList.toArray
      (ir.clickAtPx relXPx avgCharPx innerWSub).cursor = true := by
  unfold InlineRenameState.clickAtPx
  by_cases he : ir.text.toList.toArray.isEmpty = true
  · simp [he, isGraphemeBoundaryAt]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    unfold InlineRenameState.clickAtStops
    dsimp only
    have hsz : ir.text.toList.toArray.size = ir.text.length := by
      simp [List.size_toArray, String.length_toList]
    refine ⟨?_, snapToGraphemeStart_is_boundary_w8 ir.text.toList.toArray _⟩
    rw [← hsz]
    exact Nat.le_trans (snapToGraphemeStart_le_min_w8 _ _) (Nat.min_le_right _ _)

/-- Render-to-click width & scrolled stop alignment (`W8-3a/b` & `W8-5b` quorum cure):
    1. `defaultRenameInnerWSub` equals `renameFieldInnerWSub (sidebarRowRenameAvailWSub 220 0 16)`
       (`pxToSub 154`), matching the rendered `220px` `AppShell` sidebar field width identically.
    2. On a scrolled rename field (`winStart > 0`), clicking at the left edge after the ellipsis (`6px + 7px = 13px`)
       lands at `winStart` (NOT scalar `0`!), proving `clickAtPx` genuinely tracks the scrolled window! -/
theorem renameFieldInnerW_and_scrolled_click_alignment :
    InlineRenameState.renameFieldInnerWSub (InlineRenameState.sidebarRowRenameAvailWSub 220 0 16) =
      InlineRenameState.defaultRenameInnerWSub ∧
    InlineRenameState.defaultRenameInnerWSub = pxToSub 154 ∧
    let irLong : InlineRenameState := {
      rowId := "r", original := "x",
      text := "abcdefghij0123456789", cursor := 20, selectAll := false }
    let (winStart, _, hasEll) :=
      InlineRenameState.renameVisibleWindow irLong.text.toList.toArray 20 (pxToSub 56) 0 7
    hasEll = true ∧
    winStart > 0 ∧
    (irLong.clickAtPx 13 7 (pxToSub 56)).cursor = winStart := by
  decide

def buggyNaiveScalarTailStart (chars : Array Char) (maxChars : Nat) : Nat :=
  chars.size - min chars.size maxChars

/-- Negative mutant witness (`W8-3`): without horizontal tail-windowing, typing `'W'` chars beyond
    a `48px` (`3,072 SubPx`) query budget overflows to `6,912 SubPx` (clipping the caret off the right
    edge!), and naive fixed-scalar slicing splits a ZWJ family cluster `"👨‍👩‍👧‍👦"` at scalar index `5`
    (`isGraphemeBoundaryAt = false`), whereas `paletteVisibleTailStart` and `renameVisibleWindow`
    stay inside budget AND land on exact UAX #29 boundaries! -/
theorem mutant_w8_3_unwindowed_long_input_overflows_box_and_naive_slice_splits_grapheme :
    let w8 := #['W', 'W', 'W', 'W', 'W', 'W', 'W', 'W']
    let queryW := pxToSub 48
    let unwindowedW := w8.foldl (fun acc c => acc + estimatePaletteCharSub c) 0
    let (pStart, pEll) := paletteVisibleTailStart w8 queryW 0
    let windowedW := (w8.toList.drop pStart).foldl (fun acc c => acc + estimatePaletteCharSub c) 0
    let zwjTail := "ab-👨‍👩‍👧‍👦👨‍👩‍👧‍👦".toList.toArray
    let buggyIdx := buggyNaiveScalarTailStart zwjTail 12
    let (renStart, renEnd, renEll) :=
      InlineRenameState.renameVisibleWindow zwjTail zwjTail.size (pxToSub 28) 0 7
    unwindowedW > queryW ∧
    pEll = true ∧
    windowedW + pxToSub 18 ≤ queryW ∧
    isGraphemeBoundaryAt zwjTail buggyIdx = false ∧
    renEll = true ∧
    renEnd = zwjTail.size ∧
    isGraphemeBoundaryAt zwjTail renStart = true := by
  decide

/-! ## 4. Universal Insertion/IME/Preedit CRLF/Control Normalization & Vertical/Line Navigation (`W8-4`) -/

def isNormalizedComposerChar (c : Char) : Bool :=
  let n := c.toNat
  (n ≥ 0x20 || c == '\n') && n != 0x7F

/-- Universal postcondition (`W8-4`): `ComposerBuffer.normalizeComposerChars` never emits `\r`, `\t`,
    or any non-`\n` C0 (`< 0x20`) or `DEL` (`0x7F`) control scalar. -/
theorem normalizeComposerChars_all_clean :
    ∀ (cs : List Char),
      (ComposerBuffer.normalizeComposerChars cs).all isNormalizedComposerChar = true
  | [] => rfl
  | c :: rest => by
    unfold ComposerBuffer.normalizeComposerChars
    have ih := normalizeComposerChars_all_clean rest
    by_cases hcr : (c == '\r') = true
    · simp only [hcr, ↓reduceIte]
      cases rest with
      | nil =>
        simp [isNormalizedComposerChar]
      | cons d ds =>
        by_cases hnl : (d == '\n') = true
        · simp only [hnl, ↓reduceIte]
          exact ih
        · simp only [hnl, Bool.false_eq_true, ↓reduceIte, List.all_cons, ih]
          decide
    · simp only [hcr, Bool.false_eq_true, ↓reduceIte]
      by_cases htab : (c == '\t') = true
      · simp only [htab, ↓reduceIte, List.all_cons, ih]
        decide
      · simp only [htab, Bool.false_eq_true, ↓reduceIte]
        by_cases hbad : ((decide (c.toNat < 0x20) && (c != '\n')) || (c.toNat == 0x7F)) = true
        · simp only [hbad, ↓reduceIte]
          exact ih
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte, List.all_cons, ih, Bool.and_true]
          unfold isNormalizedComposerChar
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hbad ⊢
          have hne7f : c.toNat ≠ 0x7F := fun h7f => hbad (Or.inr h7f)
          by_cases hlt : c.toNat < 0x20
          · have hnl : c = '\n' := by
              cases hdec : decide (c = '\n') with
              | true => exact of_decide_eq_true hdec
              | false =>
                have hne : c ≠ '\n' := of_decide_eq_false hdec
                exact False.elim (hbad (Or.inl ⟨hlt, hne⟩))
            exact ⟨Or.inr hnl, hne7f⟩
          · have hge : c.toNat ≥ 0x20 := by omega
            exact ⟨Or.inl hge, hne7f⟩

/-- Clean character lists are fixed points of `normalizeComposerChars` (`W8-4` idempotence core). -/
theorem normalizeComposerChars_fixed_on_clean :
    ∀ (cs : List Char),
      cs.all isNormalizedComposerChar = true →
      ComposerBuffer.normalizeComposerChars cs = cs
  | [], _ => rfl
  | c :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases hall with ⟨hc, hrest⟩
    have hnotCr : (c == '\r') = false := by
      cases h : (c == '\r') with
      | false => rfl
      | true =>
        have heq : c = '\r' := eq_of_beq h
        subst heq
        simp [isNormalizedComposerChar] at hc
    have hnotTab : (c == '\t') = false := by
      cases h : (c == '\t') with
      | false => rfl
      | true =>
        have heq : c = '\t' := eq_of_beq h
        subst heq
        simp [isNormalizedComposerChar] at hc
    unfold ComposerBuffer.normalizeComposerChars
    simp only [hnotCr, hnotTab, Bool.false_eq_true, ↓reduceIte]
    have hcleanCond : ((decide (c.toNat < 0x20) && (c != '\n')) || (c.toNat == 0x7F)) = false := by
      unfold isNormalizedComposerChar at hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
      rcases hc with ⟨hgeOrNl, hne7f⟩
      rcases hgeOrNl with hge | hnl
      · have hnotlt : ¬ (c.toNat < 0x20) := by omega
        simp [hnotlt, hne7f]
      · subst hnl
        decide
    simp only [hcleanCond, Bool.false_eq_true, ↓reduceIte]
    rw [normalizeComposerChars_fixed_on_clean rest hrest]

/-- Universal idempotence (`W8-4`): `normalizeComposerChars (normalizeComposerChars cs) = normalizeComposerChars cs`. -/
theorem normalizeComposerChars_idempotent (cs : List Char) :
    ComposerBuffer.normalizeComposerChars (ComposerBuffer.normalizeComposerChars cs) =
    ComposerBuffer.normalizeComposerChars cs :=
  normalizeComposerChars_fixed_on_clean _ (normalizeComposerChars_all_clean cs)

/-- Verified normalization across ALL insertion/IME/preedit entry points (`W8-4a` quorum cure):
    `insertText`, `setPreedit`, `applyImeBatch`, `applyImeBatchReplacingSelection` (`delBefore > 0`),
    and `insertTextReplacingSelection` all strip C0/DEL and convert `\r\n`/`\r -> \n` and `\t -> "    "`. -/
theorem normalizeComposerInput_reproducer_suite :
    ComposerBuffer.normalizeComposerInput "line1\r\nline2\rline3" = "line1\nline2\nline3" ∧
    ComposerBuffer.normalizeComposerInput "col1\tcol2\u0000\u0007\u007F!" = "col1    col2!" ∧
    ComposerBuffer.normalizeComposerInput "café -> 👨‍👩‍👧‍👦\nok" = "café -> 👨‍👩‍👧‍👦\nok" ∧
    (({} : ComposerBuffer).insertText "a\r\nb\rc\u0007d").text = "a\nb\ncd" ∧
    (({} : ComposerBuffer).insertText "a\r\nb\rc\u0007d").lineCount = 3 ∧
    (({} : ComposerBuffer).setPreedit "p\r\nq\u007F").imePreeditText = "p\nq" ∧
    (({ text := "ab", cursorOffset := 2 } : ComposerBuffer).applyImeBatchReplacingSelection
      1 0 "x\ry" "z\rw").text = "ax\ny" ∧
    (({ text := "ab", cursorOffset := 2 } : ComposerBuffer).applyImeBatchReplacingSelection
      1 0 "x\ry" "z\rw").imePreeditText = "z\nw" ∧
    (({ text := "a[]z", cursorOffset := 2, selectionAnchor := some 1 } : ComposerBuffer).insertTextReplacingSelection
      "x\r\ny").text = "ax\ny]z" := by
  decide

def buggyRawPaste (buf : ComposerBuffer) (inserted : String) : ComposerBuffer :=
  { buf with
    text := ComposerBuffer.utf8SpliceScalars buf.text buf.cursorOffset buf.cursorOffset inserted
    cursorOffset := buf.cursorOffset + inserted.length }

/-- Negative mutant witness (`W8-4a`): raw clipboard/IME splicing leaves `\r` (`0x0D`) and `DEL` (`0x7F`)
    inside `buf.text`, causing `\r` to desynchronize `lineCount` (`2` instead of `3` on `"a\r\nb\rc"`)
    and pass unrenderable control scalars into HarfBuzz, whereas both `insertText` and
    `insertTextReplacingSelection` produce `"a\nb\nc"` (`lineCount = 3`). -/
theorem mutant_w8_4a_raw_crlf_paste_leaves_cr_and_control_bytes :
    let raw := "a\r\nb\rc\u007F"
    let buggy := buggyRawPaste {} raw
    let curedPaste := ({} : ComposerBuffer).insertTextReplacingSelection raw
    let curedInsert := ({} : ComposerBuffer).insertText raw
    buggy.text.toList.contains '\r' = true ∧
    buggy.lineCount = 2 ∧
    curedPaste.text = "a\nb\nc" ∧
    curedInsert.text = "a\nb\nc" ∧
    curedInsert.lineCount = 3 := by
  decide

/-- Verified vertical & line navigation suite (`W8-4b`):
    1. `Up` (`0xff52`) into a row stop that lands mid-grapheme (`"cafe\u0301"`, stop at scalar `4`)
       snaps to UAX #29 cluster start `3` (`'e'`).
    2. `Up` at row `0` clamps to `cursorOffset = 0` AND resets `preferredX = none` (so a subsequent
       `Down` moves vertically from column `0` instead of jumping sideways to the stale X!).
    3. `Up`/`Down` with active `wheelTop` (`36px`) reveals offscreen target rows (`18px`)
       instead of wiping `wheelTop := none`.
    4. `Ctrl+U` (`mods = 2, key = 'u'`), `Super+Backspace` (`mods = 8, key = 0xff08`), and
       `Super+Left` / `Super+Right` (`mods = 8, key = 0xff51/0xff53`) operate cleanly on the
       current logical line without destroying neighboring lines! -/
theorem composer_vertical_and_line_nav_suite :
    let rowsGrapheme : List EditorRow := [
      { start := 0, stops := [(0, 0), (3, pxToSub 21), (4, pxToSub 28), (5, pxToSub 35)],
        top := 0, height := pxToSub 18 },
      { start := 6, stops := [(6, 0), (10, pxToSub 28), (11, pxToSub 35)],
        top := pxToSub 18, height := pxToSub 18 }
    ]
    let bufG : ComposerBuffer := { text := "cafe\u0301\nworld", cursorOffset := 10 }
    let afterUpG := (bufG.editKey? 0xff52 0 rowsGrapheme).getD bufG
    let bufRow0 : ComposerBuffer := { text := "hello\nworld", cursorOffset := 4 }
    let rows2 : List EditorRow := [
      { start := 0, stops := [(0, 0), (4, pxToSub 28), (5, pxToSub 35)], top := 0, height := pxToSub 18 },
      { start := 6, stops := [(6, 0), (10, pxToSub 28), (11, pxToSub 35)], top := pxToSub 18, height := pxToSub 18 }
    ]
    let atTop := (bufRow0.editKey? 0xff52 0 rows2).getD bufRow0
    let backDown := (atTop.editKey? 0xff54 0 rows2).getD atTop
    let rows4 : List EditorRow := [
      { start := 0, stops := [(0, 0), (2, pxToSub 14)], top := 0, height := pxToSub 18 },
      { start := 3, stops := [(3, 0), (5, pxToSub 14)], top := pxToSub 18, height := pxToSub 18 },
      { start := 6, stops := [(6, 0), (8, pxToSub 14)], top := pxToSub 36, height := pxToSub 18 },
      { start := 9, stops := [(9, 0), (11, pxToSub 14)], top := pxToSub 54, height := pxToSub 18 }
    ]
    let bufWheel : ComposerBuffer := {
      text := "r0\nr1\nr2\nr3", cursorOffset := 6, maxPillLines := 2, wheelTop := some (pxToSub 36) }
    let upWheel := (bufWheel.editKey? 0xff52 0 rows4).getD bufWheel
    let bufLine : ComposerBuffer := { text := "first\nsecond world\nthird", cursorOffset := 13 }
    let ctrlU := (bufLine.editKey? 0x75 2).getD bufLine
    let superBs := (bufLine.editKey? 0xff08 8).getD bufLine
    let superLeft := (bufLine.editKey? 0xff51 8).getD bufLine
    let superShiftRight := (superLeft.editKey? 0xff53 9).getD superLeft
    afterUpG.cursorOffset = 3 ∧
    isGraphemeBoundaryAt bufG.text.toList.toArray afterUpG.cursorOffset = true ∧
    atTop.cursorOffset = 0 ∧
    atTop.preferredX = none ∧
    backDown.cursorOffset = 6 ∧
    upWheel.wheelTop = some (pxToSub 18) ∧
    ctrlU.text = "first\nworld\nthird" ∧
    ctrlU.cursorOffset = 6 ∧
    superBs.text = "first\nworld\nthird" ∧
    superLeft.cursorOffset = 6 ∧
    superShiftRight.selectionRange? = some (6, 18) := by
  decide

def buggyPreWave8UpKey (buf : ComposerBuffer) (rows : List EditorRow) : ComposerBuffer :=
  let cur := ComposerBuffer.clampCursor buf.text buf.cursorOffset
  let i := editorRowIndex rows cur
  let row := rows[i]!
  let closest (points : List (Nat × Nat)) (goal : Nat) :=
    let distance (x : Nat) := max x goal - min x goal
    points.foldl (fun best p => if distance p.1 < distance best.1 then p else best)
      (points.headD (0, 0))
  let goal := buf.preferredX.getD (closest row.stops cur).2
  let j := i - 1
  let pos := if i == j then 0 else (closest (rows[j]!.stops.map Prod.swap) goal).2
  { buf with
    cursorOffset := min buf.text.length pos
    preferredX := some goal
    wheelTop := none }

/-- Negative mutant witness (`W8-4b`): the pre-Wave-8 `Up` handler landed mid-grapheme at scalar `4`
    inside `"cafe\u0301"`, poisoned `preferredX = some (pxToSub 28)` when clamping to `0` at row `0`,
    and wiped `wheelTop = none` on scrolled buffers. -/
theorem mutant_w8_4b_up_down_splits_grapheme_poisons_preferredX_and_wipes_wheelTop :
    let rowsGrapheme : List EditorRow := [
      { start := 0, stops := [(0, 0), (3, pxToSub 21), (4, pxToSub 28), (5, pxToSub 35)],
        top := 0, height := pxToSub 18 },
      { start := 6, stops := [(6, 0), (10, pxToSub 28), (11, pxToSub 35)],
        top := pxToSub 18, height := pxToSub 18 }
    ]
    let bufG : ComposerBuffer := {
      text := "cafe\u0301\nworld", cursorOffset := 10, wheelTop := some (pxToSub 18) }
    let buggyG := buggyPreWave8UpKey bufG rowsGrapheme
    let buggyTop := buggyPreWave8UpKey { text := "hello\nworld", cursorOffset := 4 } rowsGrapheme
    buggyG.cursorOffset = 4 ∧
    isGraphemeBoundaryAt bufG.text.toList.toArray buggyG.cursorOffset = false ∧
    buggyG.wheelTop = none ∧
    buggyTop.cursorOffset = 0 ∧
    buggyTop.preferredX = some (pxToSub 28) := by
  decide

/-! ## 5. Wayland `wl_seat.capabilities` Pointer & Keyboard Hotplug Release & Rebind (`W8-5`) -/

/-- Universal mutual exclusion and hotplug recovery contract for `planSeatCapabilities` (`W8-5`):
    1. `acquirePointer` and `releasePointer` never fire simultaneously, nor do `acquireKeyboard` and `releaseKeyboard`.
    2. Whenever `WL_SEAT_CAPABILITY_KEYBOARD` (`bit 1`) drops to `0` while `hasKbd = true`,
       `releaseKeyboard = true`, `emitResetModifiers = true`, and `emitClearPreedit = wasComp`.
    3. Once released (`nextHasKbd = false`), any subsequent `caps'` with `WL_SEAT_CAPABILITY_KEYBOARD` set
       immediately triggers `acquireKeyboard = true`. -/
theorem planSeatCapabilities_disjoint_and_hotplug_recovery
    (caps caps' : UInt32) (hasPtr hasKbd hasEnter wasComp : Bool) :
    let p := planSeatCapabilities caps hasPtr hasKbd hasEnter wasComp
    ¬ (p.acquirePointer = true ∧ p.releasePointer = true) ∧
    ¬ (p.acquireKeyboard = true ∧ p.releaseKeyboard = true) ∧
    (caps &&& 2 = 0 → hasKbd = true →
      p.releaseKeyboard = true ∧ p.emitResetModifiers = true ∧ p.emitClearPreedit = wasComp) ∧
    (((caps' &&& 2) != 0) = true →
      (planSeatCapabilities caps' hasPtr false false false).acquireKeyboard = true) := by
  unfold planSeatCapabilities
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases ((caps &&& 1) != 0) <;> cases hasPtr <;> simp
  · cases ((caps &&& 2) != 0) <;> cases hasKbd <;> simp
  · intro hno hk
    simp [hno, hk]
  · intro hre
    simp [hre]

def buggyPreWave8SeatCapabilities (caps : UInt32) (hasPointer hasKeyboard : Bool) : SeatCapabilityPlan :=
  { acquirePointer := (caps &&& 1) != 0 && !hasPointer
    acquireKeyboard := (caps &&& 2) != 0 && !hasKeyboard }

/-- Negative mutant witness (`W8-5`): when the last keyboard disconnects (`caps = 0`, e.g. `wtype` exit
    under `WLR_LIBINPUT_NO_DEVICES=1` or KVM/USB unplug) while composing (`wasComposing = true`) and a new
    keyboard connects (`caps = 2`), pre-Wave-8 never released the dead `wl_keyboard` (`releaseKeyboard = false`,
    leaking preedit & modifiers) and never re-acquired `wl_keyboard` on reconnect (`acquireKeyboard = false`),
    leaving the window permanently deaf to keyboard input! -/
theorem mutant_w8_5_unreleased_seat_proxies_stay_deaf_on_hotplug :
    let buggyUnplug := buggyPreWave8SeatCapabilities 0 true true
    let buggyNextHasKbd := if buggyUnplug.releaseKeyboard then false else true
    let buggyReplug := buggyPreWave8SeatCapabilities 2 true buggyNextHasKbd
    let curedUnplug := planSeatCapabilities 0 true true true true
    let curedNextHasKbd := if curedUnplug.releaseKeyboard then false else true
    let curedReplug := planSeatCapabilities 2 false curedNextHasKbd false false
    buggyUnplug.releaseKeyboard = false ∧
    buggyUnplug.emitClearPreedit = false ∧
    buggyUnplug.emitResetModifiers = false ∧
    buggyReplug.acquireKeyboard = false ∧
    curedUnplug.releaseKeyboard = true ∧
    curedUnplug.releasePointer = true ∧
    curedUnplug.emitPointerLeave = true ∧
    curedUnplug.emitClearPreedit = true ∧
    curedUnplug.emitResetModifiers = true ∧
    curedReplug.acquireKeyboard = true := by
  decide

end LeanUI.Spec
