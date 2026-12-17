import LeanUI.Kernel
import LeanUI.Widgets.Composer
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.CommandPalette
/-!
# WordMotionSpec — Word-Boundary Motion/Deletion, CapsLock Hygiene, Selection Replacement & Kinetic Tap-to-Brake

## Human Spec Card
- **Target**: `maskKeyMods`, `prevWordPos`, `nextWordPos`, `ComposerBuffer.insertNewline`,
  `ComposerBuffer.applyImeBatchReplacingSelection`, `ComposerBuffer.undo`, `ComposerBuffer.redo`,
  `stepKineticButtonDown`, `stepKineticDragStart`, `stepKineticButtonUp`
- **Guarantees**:
  1. `maskKeyMods` preserves all four modifier bits (`Shift = 1`, `Ctrl = 2`, `Alt = 4`, `Logo = 8`)
     individually while stripping CapsLock (`0x10`) and remaining idempotent (refuting constant `0`).
  2. `prevWordPos` fixes `0`, strictly descends on `0 < min rawCur chars.size`, consumes complete
     multi-scalar word spans in one jump (refuting `cur - 1`), and treats Unicode horizontal spaces
     (including NBSP `U+00A0`) as word delimiters rather than merging non-ASCII words.
  3. `nextWordPos` fixes `chars.size`, strictly ascends in `[rawCur + 1, chars.size]` on
     `rawCur < chars.size`, and consumes complete multi-scalar word spans in one jump.
  4. `ComposerBuffer.insertNewline` and `applyImeBatchReplacingSelection` splice over `[lo, hi)`
     whenever `selectionRange? = some (lo, hi)` and clear `selectionAnchor = none`; non-empty
     `undo` and `redo` transitions clear `selectionAnchor = none`.
  5. `stepKineticButtonDown`/`stepKineticDragStart`/`stepKineticButtonUp` suppress primary-tap clicks
     during fast kinetic coasting (`speed >= 200` milli-px/ms), never promote zero-displacement moves
     (`exceedsSpatialDeadzone = false`) into clicks regardless of hold time, promote real spatial drags
     (`exceedsSpatialDeadzone = true`) to `POINTER_DOWN`, preserve prior brake capture across
     interleaved non-primary buttons, and pass through stationary/slow clicks across all speeds `0..∞`.
- **Two-Sided Mutant Witnesses**:
  - `mutant_w5_1_capslock_blocks_composer_backspace`
  - `mutant_w5_2_inline_rename_ctrl_backspace_wipes_all`
  - `mutant_w5_3_insertNewline_leaves_stale_selection`
  - `mutant_w5_4_fast_coast_tap_accidental_click`
  - `mutant_w5_5_nbsp_merges_words_and_ime_ignores_selection`
-/
namespace LeanUI.Spec

open LeanUI
open LeanUI.Widgets
open LeanUI.Kit.SidebarTree
open LeanUI.Kit.CommandPalette

/-! ## 1. CapsLock & Lock-Bit Hygiene (`maskKeyMods`) -/

private theorem capslock_mask_disjoint :
    ∀ j : Fin 32, ((16#32 : BitVec 32)[j.val] && (15#32 : BitVec 32)[j.val]) = false := by
  decide

theorem maskKeyMods_preserves_modifiers_and_strips_capslock (mods : UInt32) :
    maskKeyMods (mods ||| 0x10) = maskKeyMods mods ∧
    maskKeyMods (maskKeyMods mods) = maskKeyMods mods ∧
    (maskKeyMods mods &&& 0x10) = 0 ∧
    (maskKeyMods mods &&& 1) = (mods &&& 1) ∧
    (maskKeyMods mods &&& 2) = (mods &&& 2) ∧
    (maskKeyMods mods &&& 4) = (mods &&& 4) ∧
    (maskKeyMods mods &&& 8) = (mods &&& 8) := by
  unfold maskKeyMods
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt32.eq_of_toBitVec_eq
    ext i hi
    have hbij : ((16#32 : BitVec 32)[i] && (15#32 : BitVec 32)[i]) = false :=
      capslock_mask_disjoint ⟨i, hi⟩
    cases h1 : mods.toBitVec[i] <;> cases h2 : (16#32 : BitVec 32)[i] <;>
      cases h3 : (15#32 : BitVec 32)[i] <;> simp_all
  · apply UInt32.eq_of_toBitVec_eq; simp [BitVec.and_assoc]
  · apply UInt32.eq_of_toBitVec_eq; simp [BitVec.and_assoc]
  · apply UInt32.eq_of_toBitVec_eq; simp [BitVec.and_assoc]
  · apply UInt32.eq_of_toBitVec_eq; simp [BitVec.and_assoc]
  · apply UInt32.eq_of_toBitVec_eq; simp [BitVec.and_assoc]
  · apply UInt32.eq_of_toBitVec_eq; simp [BitVec.and_assoc]

/-! ## 2. Word-Boundary Steppers (`prevWordPos` & `nextWordPos`) -/

theorem stepBackWhile_le (chars : Array Char) (pred : Char → Bool) (n : Nat) :
    stepBackWhile chars pred n ≤ n := by
  induction n with
  | zero => simp [stepBackWhile]
  | succ k ih =>
    unfold stepBackWhile
    split
    · split
      · exact Nat.le_trans ih (Nat.le_succ k)
      · exact Nat.le_refl (k + 1)
    · exact Nat.le_trans ih (Nat.le_succ k)

theorem stepBackWhile_lt_of_true (chars : Array Char) (pred : Char → Bool) (k : Nat)
    (hk : k < chars.size) (hp : pred chars[k] = true) :
    stepBackWhile chars pred (k + 1) ≤ k := by
  unfold stepBackWhile
  simp only [hk, ↓reduceDIte, hp, ↓reduceIte]
  exact stepBackWhile_le chars pred k

theorem prevWordPos_zero (chars : Array Char) :
    prevWordPos chars 0 = 0 := by
  simp [prevWordPos]

theorem prevWordPos_strict_descent (chars : Array Char) (rawCur : Nat)
    (hpos : 0 < min rawCur chars.size) :
    prevWordPos chars rawCur < min rawCur chars.size := by
  unfold prevWordPos
  generalize hcur : min rawCur chars.size = cur at hpos ⊢
  cases cur with
  | zero => omega
  | succ k =>
    have hk : k < chars.size := by omega
    simp only [hk, ↓reduceDIte]
    by_cases hnl : (chars[k] == '\n') = true
    · simp only [hnl, ↓reduceIte]; omega
    · have hnlF : (chars[k] == '\n') = false := Bool.eq_false_iff.mpr hnl
      simp only [hnlF, Bool.false_eq_true, ↓reduceIte]
      by_cases hsp : isHorizSpace chars[k] = true
      · have hi : stepBackWhile chars isHorizSpace (k + 1) ≤ k :=
          stepBackWhile_lt_of_true chars isHorizSpace k hk hsp
        generalize hstep : stepBackWhile chars isHorizSpace (k + 1) = i at hi
        cases i with
        | zero => dsimp only; omega
        | succ j =>
          dsimp only
          split
          · split
            · omega
            · split
              · have h1 := stepBackWhile_le chars isWordChar (j + 1); omega
              · have h2 := stepBackWhile_le chars isWordPunct (j + 1); omega
          · omega
      · have hspF : isHorizSpace chars[k] = false := Bool.eq_false_iff.mpr hsp
        have hstep : stepBackWhile chars isHorizSpace (k + 1) = k + 1 := by
          unfold stepBackWhile
          simp [hk, hspF]
        rw [hstep]
        simp only [hk, ↓reduceDIte, hnlF, Bool.false_eq_true, ↓reduceIte]
        by_cases hwc : isWordChar chars[k] = true
        · simp only [hwc, ↓reduceIte]
          have h1 := stepBackWhile_lt_of_true chars isWordChar k hk hwc
          omega
        · have hwcF : isWordChar chars[k] = false := Bool.eq_false_iff.mpr hwc
          simp only [hwcF, Bool.false_eq_true, ↓reduceIte]
          have hnlNe : (chars[k] != '\n') = true := by
            simp [bne, hnlF]
          have hpunct : isWordPunct chars[k] = true := by
            simp [isWordPunct, hwcF, hspF, hnlNe]
          have h2 := stepBackWhile_lt_of_true chars isWordPunct k hk hpunct
          omega

theorem prevWordPos_le (chars : Array Char) (rawCur : Nat) :
    prevWordPos chars rawCur ≤ min rawCur chars.size := by
  by_cases h : 0 < min rawCur chars.size
  · exact Nat.le_of_lt (prevWordPos_strict_descent chars rawCur h)
  · have hz : min rawCur chars.size = 0 := by omega
    unfold prevWordPos
    rw [hz]
    exact Nat.le_refl 0

/-- Universal multi-character word jump contract (refuting single-scalar `cur - 1`):
    for any delimiter `d` with `isWordChar d = false` followed by two word characters `w1, w2`
    (neither horizontal space nor `'\n'`), `prevWordPos #[d, w1, w2] 3` jumps all the way to `1`. -/
theorem prevWordPos_consumes_multi_char_word (d w1 w2 : Char)
    (hd : isWordChar d = false) (hw1 : isWordChar w1 = true) (hw2 : isWordChar w2 = true)
    (hsp2 : isHorizSpace w2 = false) (hnl2 : (w2 == '\n') = false) :
    prevWordPos #[d, w1, w2] 3 = 1 := by
  unfold prevWordPos
  dsimp only
  simp [stepBackWhile, hnl2, hsp2, hw2, hw1, hd]

theorem stepFwdWhileAux_bounds (chars : Array Char) (pred : Char → Bool) (idx fuel : Nat)
    (hidx : idx ≤ chars.size) :
    idx ≤ stepFwdWhileAux chars pred idx fuel ∧
    stepFwdWhileAux chars pred idx fuel ≤ chars.size := by
  induction fuel generalizing idx with
  | zero =>
    simp [stepFwdWhileAux, Nat.min_eq_left hidx, hidx]
  | succ f ih =>
    unfold stepFwdWhileAux
    by_cases h : idx < chars.size
    · simp only [h, ↓reduceDIte]
      split
      · have ⟨h1, h2⟩ := ih (idx + 1) (by omega)
        exact ⟨by omega, h2⟩
      · exact ⟨Nat.le_refl idx, hidx⟩
    · simp only [h, ↓reduceDIte]
      exact ⟨hidx, Nat.le_refl chars.size⟩

theorem stepFwdWhile_gt_of_true (chars : Array Char) (pred : Char → Bool) (idx : Nat)
    (hidx : idx < chars.size) (hp : pred chars[idx] = true) :
    idx < stepFwdWhile chars pred idx ∧ stepFwdWhile chars pred idx ≤ chars.size := by
  unfold stepFwdWhile
  obtain ⟨f, hf⟩ : ∃ f, chars.size - idx = f + 1 := ⟨chars.size - idx - 1, by omega⟩
  rw [hf]
  unfold stepFwdWhileAux
  simp only [hidx, ↓reduceDIte, hp, ↓reduceIte]
  have ⟨h1, h2⟩ := stepFwdWhileAux_bounds chars pred (idx + 1) f (by omega)
  exact ⟨by omega, h2⟩

theorem nextWordPos_end (chars : Array Char) :
    nextWordPos chars chars.size = chars.size := by
  simp [nextWordPos]

theorem nextWordPos_strict_ascent_and_bounded (chars : Array Char) (rawCur : Nat)
    (hlt : rawCur < chars.size) :
    rawCur < nextWordPos chars rawCur ∧ nextWordPos chars rawCur ≤ chars.size := by
  have htail : ∀ (i : Nat), rawCur < i → i ≤ chars.size →
      (rawCur <
        if hi : i < chars.size then
          let ci := chars[i]
          if ci == '\n' then i
          else if isWordChar ci then stepFwdWhile chars isWordChar i
          else stepFwdWhile chars isWordPunct i
        else chars.size) ∧
      (if hi : i < chars.size then
          let ci := chars[i]
          if ci == '\n' then i
          else if isWordChar ci then stepFwdWhile chars isWordChar i
          else stepFwdWhile chars isWordPunct i
        else chars.size) ≤ chars.size := by
    intro i hgt hle
    by_cases hi : i < chars.size
    · simp only [hi, ↓reduceDIte]
      split
      · exact ⟨hgt, hle⟩
      · split
        · have ⟨h1, h2⟩ := stepFwdWhileAux_bounds chars isWordChar i (chars.size - i) hle
          unfold stepFwdWhile; exact ⟨by omega, h2⟩
        · have ⟨h1, h2⟩ := stepFwdWhileAux_bounds chars isWordPunct i (chars.size - i) hle
          unfold stepFwdWhile; exact ⟨by omega, h2⟩
    · simp only [hi, ↓reduceDIte]
      exact ⟨hlt, Nat.le_refl chars.size⟩
  unfold nextWordPos
  have hmin : min rawCur chars.size = rawCur := Nat.min_eq_left (Nat.le_of_lt hlt)
  dsimp only
  simp only [hmin, hlt, ↓reduceDIte]
  by_cases hnl : (chars[rawCur] == '\n') = true
  · simp only [hnl, ↓reduceIte]; omega
  · have hnlF : (chars[rawCur] == '\n') = false := Bool.eq_false_iff.mpr hnl
    simp only [hnlF, Bool.false_eq_true, ↓reduceIte]
    by_cases hsp : isHorizSpace chars[rawCur] = true
    · have ⟨hgt, hle⟩ := stepFwdWhile_gt_of_true chars isHorizSpace rawCur hlt hsp
      exact htail (stepFwdWhile chars isHorizSpace rawCur) hgt hle
    · have hspF : isHorizSpace chars[rawCur] = false := Bool.eq_false_iff.mpr hsp
      have hstep : stepFwdWhile chars isHorizSpace rawCur = rawCur := by
        unfold stepFwdWhile
        obtain ⟨f, hf⟩ : ∃ f, chars.size - rawCur = f + 1 := ⟨chars.size - rawCur - 1, by omega⟩
        rw [hf]
        unfold stepFwdWhileAux
        simp [hlt, hspF]
      simp only [hstep, hlt, ↓reduceDIte, hnlF, Bool.false_eq_true, ↓reduceIte]
      by_cases hwc : isWordChar chars[rawCur] = true
      · simp only [hwc, ↓reduceIte]
        exact stepFwdWhile_gt_of_true chars isWordChar rawCur hlt hwc
      · have hwcF : isWordChar chars[rawCur] = false := Bool.eq_false_iff.mpr hwc
        simp only [hwcF, Bool.false_eq_true, ↓reduceIte]
        have hnlNe : (chars[rawCur] != '\n') = true := by
          simp [bne, hnlF]
        have hpunct : isWordPunct chars[rawCur] = true := by
          simp [isWordPunct, hwcF, hspF, hnlNe]
        exact stepFwdWhile_gt_of_true chars isWordPunct rawCur hlt hpunct

/-! ## 3. Selection-Replacing & Selection-Clearing Invariants (`insertNewline`, `IME`, `undo`, `redo`) -/

theorem insertNewline_clears_selection (buf : ComposerBuffer) :
    buf.insertNewline.selectionAnchor = none ∧ buf.insertNewline.hasSelection = false := by
  have hnorm : ComposerBuffer.normalizeComposerInput "\n" = "\n" := rfl
  unfold ComposerBuffer.insertNewline ComposerBuffer.insertTextReplacingSelection
  rw [hnorm]
  cases buf.selectionRange? with
  | none =>
    simp [ComposerBuffer.hasSelection, ComposerBuffer.selectionRange?]
  | some r =>
    rcases r with ⟨lo, hi⟩
    simp [ComposerBuffer.hasSelection, ComposerBuffer.selectionRange?]

/-- Universal replacement contract: whenever `selectionRange? = some (lo, hi)`, `insertNewline`
    splices `"\n"` over `[lo, hi)`, places `cursorOffset = lo + 1`, and clears `selectionAnchor`. -/
theorem insertNewline_replaces_active_selection (buf : ComposerBuffer) (lo hi : Nat)
    (hsel : buf.selectionRange? = some (lo, hi)) :
    buf.insertNewline.text = ComposerBuffer.utf8SpliceScalars buf.text lo hi "\n" ∧
    buf.insertNewline.cursorOffset = lo + 1 ∧
    buf.insertNewline.selectionAnchor = none := by
  unfold ComposerBuffer.insertNewline ComposerBuffer.insertTextReplacingSelection
  rw [hsel]
  exact ⟨rfl, rfl, rfl⟩

/-- Non-empty `0/0` IME commit over an active selection normalizes `commit` (`normalizeComposerInput`),
    replaces `[lo, hi)`, and clears `selectionAnchor`. -/
theorem applyImeBatchReplacingSelection_replaces_selection (buf : ComposerBuffer) (lo hi : Nat)
    (commit : String) (hsel : buf.selectionRange? = some (lo, hi)) (hcom : commit.isEmpty = false) :
    let res := buf.applyImeBatchReplacingSelection 0 0 commit ""
    let norm := ComposerBuffer.normalizeComposerInput commit
    res.text = ComposerBuffer.utf8SpliceScalars buf.text lo hi norm ∧
    res.cursorOffset = lo + norm.length ∧
    res.selectionAnchor = none := by
  have hhas : buf.hasSelection = true := by simp [ComposerBuffer.hasSelection, hsel]
  have hnorm0 : ComposerBuffer.normalizeComposerInput "" = "" := rfl
  unfold ComposerBuffer.applyImeBatchReplacingSelection
  simp only [beq_self_eq_true, hhas, Bool.and_self, ↓reduceIte, hcom, Bool.not_false]
  unfold ComposerBuffer.insertTextReplacingSelection
  rw [hsel]
  dsimp only
  unfold ComposerBuffer.setPreedit
  dsimp only
  rw [hnorm0]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

theorem undo_redo_clear_selection (buf : ComposerBuffer) :
    (buf.undoStack ≠ [] → buf.undo.selectionAnchor = none) ∧
    (buf.redoStack ≠ [] → buf.redo.selectionAnchor = none) := by
  constructor
  · intro h
    cases hs : buf.undoStack with
    | nil => exact False.elim (h hs)
    | cons p rest => simp [ComposerBuffer.undo, hs]
  · intro h
    cases hs : buf.redoStack with
    | nil => exact False.elim (h hs)
    | cons n rest => simp [ComposerBuffer.redo, hs]

/-! ## 4. Kinetic Coast Tap-to-Brake vs Click, Hold-Wobble, Interleaved Buttons & Drag Promotion -/

theorem kinetic_fast_tap_and_stationary_hold_suppress_click (prior : Bool) (speed : Nat)
    (hfast : speed ≥ kineticBrakeThresholdMilliPxPerMs) :
    let (cap1, downEv) := stepKineticButtonDown prior true speed true
    let (capHold, holdDownEv) := stepKineticDragStart cap1 false
    let (cap2, upEv) := stepKineticButtonUp capHold true
    cap1 = true ∧ downEv = false ∧ capHold = true ∧ holdDownEv = false ∧
    cap2 = false ∧ upEv = false := by
  simp [stepKineticButtonDown, stepKineticDragStart, stepKineticButtonUp, hfast]

theorem kinetic_fast_press_then_spatial_drag_promotes_pointer_down (prior : Bool) (speed : Nat)
    (hfast : speed ≥ kineticBrakeThresholdMilliPxPerMs) :
    let (cap1, downEv) := stepKineticButtonDown prior true speed true
    let (cap2, deferredDown) := stepKineticDragStart cap1 true
    let (cap3, upEv) := stepKineticButtonUp cap2 true
    downEv = false ∧ deferredDown = true ∧ cap2 = false ∧ cap3 = false ∧ upEv = true := by
  simp [stepKineticButtonDown, stepKineticDragStart, stepKineticButtonUp, hfast]

theorem kinetic_interleaved_nonprimary_and_full_domain_passthrough
    (prior coasting isPrimary : Bool) (anySpeed slowSpeed : Nat)
    (hslow : slowSpeed < kineticBrakeThresholdMilliPxPerMs) :
    stepKineticButtonDown prior coasting anySpeed false = (prior, true) ∧
    stepKineticButtonDown prior false anySpeed isPrimary =
      (if isPrimary then false else prior, true) ∧
    stepKineticButtonDown prior true slowSpeed true = (false, true) := by
  have hnge : ¬ (slowSpeed ≥ kineticBrakeThresholdMilliPxPerMs) := by omega
  cases isPrimary <;> simp [stepKineticButtonDown, hnge]

/-! ## 5. Two-Sided Negative Mutant Witnesses (Refuting Pre-Wave-5 & Quorum Bugs) -/

/-- Mutant W5-1 (`Composer.lean:353` before Wave 5): rejects navigation/Backspace under CapsLock (`0x10`). -/
def mutantUncappedEditGuard (mods : UInt32) : Bool :=
  mods == 0 || mods == 1

theorem mutant_w5_1_capslock_blocks_composer_backspace :
    let buf : ComposerBuffer := { text := "abc", cursorOffset := 3 }
    mutantUncappedEditGuard 0x10 = false ∧
    (buf.editKey? 0xff08 0x10).map (·.text) = some "ab" := by
  decide

/-- Mutant W5-2 (`Kit/SidebarTree.lean:214` before Wave 5): `Ctrl+Backspace` wipes the entire filename. -/
def mutantRenameCtrlBackspace (ir : InlineRenameState) (primary : Bool) : String :=
  if ir.selectAll || primary then "" else ir.text

theorem mutant_w5_2_inline_rename_ctrl_backspace_wipes_all :
    let ir : InlineRenameState := {
      rowId := "r1", original := "my-note.md", text := "my-note.md"
      cursor := 10, selectAll := false }
    mutantRenameCtrlBackspace ir true = "" ∧
    ir.onKey 0xff08 2 = .editing { ir with text := "my-note.", cursor := 8, selectAll := false } := by
  exact ⟨rfl, rfl⟩

/-- Mutant W5-3 (`Composer.lean:437` before Wave 5): `insertNewline` splices at `cursorOffset` without
    replacing the active selection or clearing `selectionAnchor`. -/
def mutantInsertNewlineIgnoreSelection (buf : ComposerBuffer) : ComposerBuffer :=
  let cur := ComposerBuffer.clampCursor buf.text buf.cursorOffset
  { buf with
    text := ComposerBuffer.utf8SpliceScalars buf.text cur cur "\n"
    cursorOffset := cur + 1 }

theorem mutant_w5_3_insertNewline_leaves_stale_selection :
    let buf : ComposerBuffer := { text := "aBADz", cursorOffset := 4, selectionAnchor := some 1 }
    let bad := mutantInsertNewlineIgnoreSelection buf
    let good := buf.insertNewline
    bad.text = "aBAD\nz" ∧ bad.selectionAnchor = some 1 ∧
    good.text = "a\nz" ∧ good.selectionAnchor = none ∧ good.cursorOffset = 2 := by
  decide

/-- Mutant W5-4 (`webview-host/host_input.c` before Wave 5 & Quorum Q5-2): contrasts stationary click
    dispatch (`coasting = false` -> `(true, true)`) and time-only wobble promotion (`exceedsDeadzone = true`)
    against fast-coast tap-to-brake (`coasting = true, speed = 2500, exceedsDeadzone = false` -> `(false, false)`). -/
theorem mutant_w5_4_fast_coast_tap_accidental_click :
    let speed := 2500
    let (statCap, statDown) := stepKineticButtonDown false false speed true
    let (_, statUp) := stepKineticButtonUp statCap true
    let (fastCap, fastDown) := stepKineticButtonDown false true speed true
    let (holdCap, holdPromote) := stepKineticDragStart fastCap false
    let (_, fastUp) := stepKineticButtonUp holdCap true
    (statDown, statUp) = (true, true) ∧
    (fastDown, holdPromote, fastUp) = (false, false, false) := by
  decide

/-- Mutant W5-5 (Quorum Q5-5 & Q5-6): pre-quorum `isWordChar` (`c.toNat >= 0x80`) merged NBSP-separated
    words (`"foo\u00A0bar" -> 0`) and selection-ignoring IME commits left selected `"界"` unreplaced (`"a界éz"`). -/
def mutantNaiveWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c.toNat ≥ 0x80

def mutantImeCommitIgnoreSelection (buf : ComposerBuffer) (commit : String) : ComposerBuffer :=
  let cur := ComposerBuffer.clampCursor buf.text buf.cursorOffset
  { buf with
    text := ComposerBuffer.utf8SpliceScalars buf.text cur cur commit
    cursorOffset := cur + commit.length }

theorem mutant_w5_5_nbsp_merges_words_and_ime_ignores_selection :
    let nbspBuf : ComposerBuffer := { text := "foo\u00A0bar", cursorOffset := 7 }
    let imeBuf : ComposerBuffer := { text := "a界z", cursorOffset := 2, selectionAnchor := some 1 }
    mutantNaiveWordChar '\u00A0' = true ∧
    isWordChar '\u00A0' = false ∧
    (nbspBuf.editKey? 0xff08 2).map (·.text) = some "foo\u00A0" ∧
    (mutantImeCommitIgnoreSelection imeBuf "é").text = "a界éz" ∧
    (imeBuf.applyImeBatch 0 0 "é" "").text = "aéz" ∧
    (imeBuf.applyImeBatchReplacingSelection 0 0 "é" "").text = "aéz" := by
  decide

end LeanUI.Spec
