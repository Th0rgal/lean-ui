import LeanUI.Text
import LeanUI.VulkanPipeline
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.CommandPalette
import LeanUI.Spec.KitComposerCacheSpec
import LeanUI.Spec.PointerScaleCoalesceSpec
/-!
# CommandPaletteLruCoalesceSpec — Mid-Query CommandPalette, Bounded ResolvedRun LRU, Bidi Stops & Universal `O(N)` Coalesce

## Human Spec Card
- **Target**:
  - `lean/LeanUI/VulkanPipeline.lean` (`Vk.scanUnclippedAux`, `Vk.batchUnclipped`,
    `Vk.batchUnclippedBoth`, `Vk.tryMergeDraws`, `Vk.coalesceDrawOpRefStep`,
    `Vk.coalesceDrawOpFastStep`, `Vk.coalesceDrawOpsQuadraticRef`, `Vk.coalesceDrawOps`)
  - `lean/LeanUI/Kit/CommandPalette.lean` (`PaletteState.normalizePaletteChars`,
    `coveredUtf8Scalars`, `canonicalCursor`, `effectiveCursor`, `insertText`, `setPreedit`,
    `applyImeBatch`, `onKey`, `paletteVisibleWindow`, `clickAtPx`)
  - `lean/LeanUI/Text.lean` & `lean/LeanUI/Kit/Shaper.lean` (`GlyphAtlasCache.insertTwoGenMap`,
    `lookupTwoGenMap`, `lookupResolvedRun`, `insertResolvedRun`)
  - `lean/LeanUI/Kit/SidebarTree.lean` (`InlineRenameState.normalizeSingleLineChars`,
    `applyImeBatch`, `dedupStopsByScalarAux`, `stopsFromShapedRunsBidi`, `clickAtShapedRuns`)
- **Proved (Universally Quantified)**:
  1. **Universal Machine-Checked Equivalence of `O(N)` `Vk.coalesceDrawOps` (`W10-4`)**:
     For **every** `insts : Array Vk.GpuPrimRecord`, `ops : Array Vk.RenderOp`, and
     `activeClip : Rect` (`coalesceDrawOps_eq_quadraticRef`), single-pass `Vk.coalesceDrawOps`
     equals `Vk.coalesceDrawOpsQuadraticRef`.
  2. **`CommandPalette` Caret Bounds, Grapheme Alignment & Input Hygiene (`W10-1`)**:
     `PaletteState.effectiveCursor` and `PaletteState.clickAtPx` always lie in `[0, st.query.length]`
     on a UAX #29 extended-grapheme boundary (`palette_effectiveCursor_bounded_and_grapheme_aligned`,
     `palette_clickAtPx_clears_selectedAll_and_grapheme_aligned`); `normalizePaletteChars_all_clean`
     proves every output scalar is single-line printable (`≥ 0x20`, `≠ 0x7f`, no `\r`/`\n`/`\t`).
  3. **2-Generation Zero-Allocation `GlyphAtlasCache` Bounds & Rollover Retention (`W10-2`)**:
     `lookupResolvedRun_young_hit_zero_mutation_and_reapplies_style` proves `0` map size changes on
     steady-state hits; `insertTwoGenMap_size_le_cap` proves `young'.size ≤ cap ∧ old'.size ≤ cap`
     across all insertions/rotations; `mutant_w10_2` universally proves rollover hit retention over
     arbitrary `[BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]`.
  4. **Global Non-Adjacent Shaped-Cluster Stop Uniqueness (`W10-3`)**:
     `stopsFromShapedRunsBidi_nodup_and_grapheme_boundaries` proves `List.Nodup (stops.map Prod.fst)`
     and UAX #29 boundary clamping `≤ min chars.size winEnd` across arbitrary visual glyph runs.
- **Concrete & Two-Sided Mutant-Refuted**:
  - Mid-query word jumps, insertions, forward word-deletes, CRLF/Tab pastes, `240`-scalar zalgo/cap
    preservation, `clickAtPx`, and UTF-8 `applyImeBatch` splices (`palette_mid_query_word_edit_suite`,
    `palette_paste_and_click_suite`, `palette_and_rename_ime_surrounding_delete_suite`,
    `palette_zalgo_cap_and_selectedAll_ime_splice_suite`) + 4 two-sided mutant witnesses (`mutant_w10_1`..`4`).
- **Unchecked / Outside Scope**:
  - Pointer click-to-caret inside `queryBox` while an active uncommitted IME `preedit` string is
    displayed mid-query (preedit width is reserved in `paletteVisibleWindow` budget, not stop offsets);
    full RTL glyph right-edge caret inversion (stops deduplicate in left-to-right visual scan order);
    `Home`/`End` remap to text caret when `!query.isEmpty` (`PageUp`/`PageDown` & `Ctrl+Home/End`
    navigate result list).
- **Positive Reachable Trace**:
  - `openFresh -> insertText "ab cd" -> Ctrl+Left (cursor = some 3) -> insertText "x "`
    `-> Ctrl+Delete ("ab x ", cursor = none)`.
- **Assumptions**:
  - Wayland `zwp_text_input_v3.delete_surrounding_text` byte counts are relative to the UTF-8 caret.
- **Two-Sided Mutant Witnesses**:
  - `mutant_w10_1_append_only_palette_corrupts_mid_query_edit_and_merges_multiline_paste`
  - `mutant_w10_2_full_clear_resolvedMap_wipes_hot_working_set_at_capacity`
  - `mutant_w10_3_adjacent_only_dedup_emits_duplicate_bidi_scalar_stops`
  - `mutant_w10_4_unclipped_flag_ignoring_activeClip_merges_overflowing_scissor_chain`
-/
namespace LeanUI.Spec

open LeanUI
open LeanUI.Kit.SidebarTree
open LeanUI.Kit.CommandPalette

/-! ## 1. Universal Equivalence of Single-Pass `O(N)` `Vk.coalesceDrawOps` (`W10-4`) -/

/-- `scanUnclippedAux`'s third projection (`clipped`) depends only on `(insts, sc, idx, rem)`. -/
theorem scanUnclippedAux_clipped_indep (insts : Array Vk.GpuPrimRecord) (sc : Rect) :
    ∀ (rem idx : Nat) (clip1 clip2 : Rect) (s1 s2 : Nat) (b1 b2 : Bool),
      (Vk.scanUnclippedAux insts sc clip1 idx rem s1 b1).2.2 =
        (Vk.scanUnclippedAux insts sc clip2 idx rem s2 b2).2.2
  | 0, _, _, _, _, _, _, _ => rfl
  | rem + 1, idx, clip1, clip2, s1, s2, b1, b2 => by
    unfold Vk.scanUnclippedAux
    by_cases h : idx < insts.size
    · simp only [h, ↓reduceDIte]
      by_cases hr : (!Vk.rectInside insts[idx].dst sc) = true
      · simp [hr]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        exact scanUnclippedAux_clipped_indep insts sc rem (idx + 1) clip1 clip2 (s1 + 1) (s2 + 1)
          (b1 && Vk.rectInside insts[idx].dst clip1) (b2 && Vk.rectInside insts[idx].dst clip2)
    · simp [h]

theorem batchUnclipped_eq_proj (insts : Array Vk.GpuPrimRecord) (first count : Nat) (sc : Rect) :
    Vk.batchUnclipped insts first count sc =
      (!(Vk.scanUnclippedAux insts sc sc first count 0 true).2.2 && decide (count > 0)) := by
  unfold Vk.batchUnclipped
  rcases Vk.scanUnclippedAux insts sc sc first count 0 true with ⟨_, _, _⟩
  rfl

theorem batchUnclippedBoth_eq_proj (insts : Array Vk.GpuPrimRecord) (first count : Nat)
    (sc clip : Rect) :
    Vk.batchUnclippedBoth insts first count sc clip =
      let r := Vk.scanUnclippedAux insts sc clip first count 0 true
      let ok := !r.2.2 && decide (count > 0)
      (ok, ok && r.2.1) := by
  unfold Vk.batchUnclippedBoth
  rcases Vk.scanUnclippedAux insts sc clip first count 0 true with ⟨_, _, _⟩
  rfl

theorem batchUnclippedBoth_fst_eq_batchUnclipped (insts : Array Vk.GpuPrimRecord)
    (first count : Nat) (sc clip : Rect) :
    (Vk.batchUnclippedBoth insts first count sc clip).1 =
      Vk.batchUnclipped insts first count sc := by
  rw [batchUnclippedBoth_eq_proj, batchUnclipped_eq_proj]
  dsimp only
  rw [scanUnclippedAux_clipped_indep insts sc count first clip sc 0 0 true true]

/-- When `scanUnclippedAux` succeeds (`clipped = false`), it advances `scanned` by `rem` and
conjunctively folds `inClip` onto the initial accumulator `b`. -/
theorem scanUnclippedAux_unclipped_eval (insts : Array Vk.GpuPrimRecord) (sc clip : Rect) :
    ∀ (rem idx s : Nat) (b : Bool),
      (Vk.scanUnclippedAux insts sc clip idx rem 0 true).2.2 = false →
      Vk.scanUnclippedAux insts sc clip idx rem s b =
        (s + rem, b && (Vk.scanUnclippedAux insts sc clip idx rem 0 true).2.1, false)
  | 0, _, s, b, _ => by
    simp [Vk.scanUnclippedAux]
  | rem + 1, idx, s, b, hok => by
    unfold Vk.scanUnclippedAux at hok ⊢
    by_cases h : idx < insts.size
    · simp only [h, ↓reduceDIte] at hok ⊢
      by_cases hr : (!Vk.rectInside insts[idx].dst sc) = true
      · simp [hr] at hok
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hok0 : (Vk.scanUnclippedAux insts sc clip (idx + 1) rem 0 true).2.2 = false := by
          rw [scanUnclippedAux_clipped_indep insts sc rem (idx + 1) clip clip 0 1 true
            (true && Vk.rectInside insts[idx].dst clip)]
          exact hok
        rw [scanUnclippedAux_unclipped_eval insts sc clip rem (idx + 1) (s + 1)
          (b && Vk.rectInside insts[idx].dst clip) hok0]
        rw [scanUnclippedAux_unclipped_eval insts sc clip rem (idx + 1) 1
          (true && Vk.rectInside insts[idx].dst clip) hok0]
        simp only [Bool.true_and, Bool.and_assoc]
        exact Prod.ext (by omega) rfl
    · simp [h] at hok

/-- Associative range split of `Vk.scanUnclippedAux` across `k + rem` instances. -/
theorem scanUnclippedAux_split (insts : Array Vk.GpuPrimRecord) (sc clip : Rect) :
    ∀ (k rem idx s : Nat) (b : Bool),
      let r1 := Vk.scanUnclippedAux insts sc clip idx k s b
      Vk.scanUnclippedAux insts sc clip idx (k + rem) s b =
        if r1.2.2 then (r1.1, r1.2.1, true)
        else Vk.scanUnclippedAux insts sc clip (idx + k) rem r1.1 r1.2.1
  | 0, rem, idx, s, b => by
    simp [Vk.scanUnclippedAux]
  | k + 1, rem, idx, s, b => by
    dsimp only
    have hsum : k + 1 + rem = (k + rem) + 1 := by omega
    rw [hsum]
    have hL :
        Vk.scanUnclippedAux insts sc clip idx ((k + rem) + 1) s b =
          if h : idx < insts.size then
            if !Vk.rectInside insts[idx].dst sc then (s, b, true)
            else Vk.scanUnclippedAux insts sc clip (idx + 1) (k + rem) (s + 1)
              (b && Vk.rectInside insts[idx].dst clip)
          else (s, b, true) := rfl
    have hR :
        Vk.scanUnclippedAux insts sc clip idx (k + 1) s b =
          if h : idx < insts.size then
            if !Vk.rectInside insts[idx].dst sc then (s, b, true)
            else Vk.scanUnclippedAux insts sc clip (idx + 1) k (s + 1)
              (b && Vk.rectInside insts[idx].dst clip)
          else (s, b, true) := rfl
    rw [hL, hR]
    by_cases h : idx < insts.size
    · simp only [h, ↓reduceDIte]
      by_cases hr : (!Vk.rectInside insts[idx].dst sc) = true
      · simp [hr]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        have ih := scanUnclippedAux_split insts sc clip k rem (idx + 1) (s + 1)
          (b && Vk.rectInside insts[idx].dst clip)
        dsimp only at ih
        have hidx : idx + 1 + k = idx + (k + 1) := by omega
        rw [hidx] at ih
        exact ih
    · simp [h]

/-- Under `scNew = Vk.widenScissor sc1 sc2 clip`, any prefix unclipped by `sc1` is unclipped by `scNew`
iff its `inClip` fold is `true` (left batch of a scissor union). -/
theorem scanUnclippedAux_widen_left (insts : Array Vk.GpuPrimRecord) (sc1 sc2 clip : Rect) :
    ∀ (rem idx s : Nat),
      (Vk.scanUnclippedAux insts sc1 clip idx rem 0 true).2.2 = false →
      if (Vk.scanUnclippedAux insts sc1 clip idx rem 0 true).2.1 then
        Vk.scanUnclippedAux insts (Vk.widenScissor sc1 sc2 clip) clip idx rem s true =
          (s + rem, true, false)
      else
        (Vk.scanUnclippedAux insts (Vk.widenScissor sc1 sc2 clip) clip idx rem s true).2.2 = true
  | 0, _, s, _ => by
    simp [Vk.scanUnclippedAux]
  | rem + 1, idx, s, hok => by
    have hstep1 :
        Vk.scanUnclippedAux insts sc1 clip idx (rem + 1) 0 true =
          if h : idx < insts.size then
            if !Vk.rectInside insts[idx].dst sc1 then (0, true, true)
            else Vk.scanUnclippedAux insts sc1 clip (idx + 1) rem 1
              (true && Vk.rectInside insts[idx].dst clip)
          else (0, true, true) := rfl
    have hstepW :
        Vk.scanUnclippedAux insts (Vk.widenScissor sc1 sc2 clip) clip idx (rem + 1) s true =
          if h : idx < insts.size then
            if !Vk.rectInside insts[idx].dst (Vk.widenScissor sc1 sc2 clip) then (s, true, true)
            else Vk.scanUnclippedAux insts (Vk.widenScissor sc1 sc2 clip) clip (idx + 1) rem (s + 1)
              (true && Vk.rectInside insts[idx].dst clip)
          else (s, true, true) := rfl
    rw [hstep1] at hok ⊢
    rw [hstepW]
    by_cases h : idx < insts.size
    · simp only [h, ↓reduceDIte] at hok ⊢
      by_cases hr1 : (!Vk.rectInside insts[idx].dst sc1) = true
      · simp [hr1] at hok
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hin1 : Vk.rectInside insts[idx].dst sc1 = true := by
          revert hr1; cases Vk.rectInside insts[idx].dst sc1 <;> simp
        have hwiden :
            Vk.rectInside insts[idx].dst (Vk.widenScissor sc1 sc2 clip) =
              Vk.rectInside insts[idx].dst clip :=
          rectInside_widenScissor_iff_inside_clip_left insts[idx].dst sc1 sc2 clip hin1
        have hok0 : (Vk.scanUnclippedAux insts sc1 clip (idx + 1) rem 0 true).2.2 = false := by
          rw [scanUnclippedAux_clipped_indep insts sc1 rem (idx + 1) clip clip 0 1 true
            (true && Vk.rectInside insts[idx].dst clip)]
          exact hok
        rw [scanUnclippedAux_unclipped_eval insts sc1 clip rem (idx + 1) 1
          (true && Vk.rectInside insts[idx].dst clip) hok0]
        simp only [hwiden, Bool.true_and]
        by_cases hrc : Vk.rectInside insts[idx].dst clip = true
        · simp only [hrc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          have ih := scanUnclippedAux_widen_left insts sc1 sc2 clip rem (idx + 1) (s + 1) hok0
          by_cases hrest : (Vk.scanUnclippedAux insts sc1 clip (idx + 1) rem 0 true).2.1 = true
          · simp only [hrest, ↓reduceIte] at ih ⊢
            rw [ih]
            exact Prod.ext (by omega) rfl
          · simp only [hrest, Bool.false_eq_true, ↓reduceIte] at ih ⊢
            exact ih
        · have hrcf : Vk.rectInside insts[idx].dst clip = false :=
            Bool.eq_false_iff.mpr hrc
          simp [hrcf]
    · simp [h] at hok

/-- Symmetric right-scissor lemma under `scNew = Vk.widenScissor sc1 sc2 clip`. -/
theorem scanUnclippedAux_widen_right (insts : Array Vk.GpuPrimRecord) (sc1 sc2 clip : Rect) :
    ∀ (rem idx s : Nat),
      (Vk.scanUnclippedAux insts sc2 clip idx rem 0 true).2.2 = false →
      if (Vk.scanUnclippedAux insts sc2 clip idx rem 0 true).2.1 then
        Vk.scanUnclippedAux insts (Vk.widenScissor sc1 sc2 clip) clip idx rem s true =
          (s + rem, true, false)
      else
        (Vk.scanUnclippedAux insts (Vk.widenScissor sc1 sc2 clip) clip idx rem s true).2.2 = true
  | 0, _, s, _ => by
    simp [Vk.scanUnclippedAux]
  | rem + 1, idx, s, hok => by
    have hstep2 :
        Vk.scanUnclippedAux insts sc2 clip idx (rem + 1) 0 true =
          if h : idx < insts.size then
            if !Vk.rectInside insts[idx].dst sc2 then (0, true, true)
            else Vk.scanUnclippedAux insts sc2 clip (idx + 1) rem 1
              (true && Vk.rectInside insts[idx].dst clip)
          else (0, true, true) := rfl
    have hstepW :
        Vk.scanUnclippedAux insts (Vk.widenScissor sc1 sc2 clip) clip idx (rem + 1) s true =
          if h : idx < insts.size then
            if !Vk.rectInside insts[idx].dst (Vk.widenScissor sc1 sc2 clip) then (s, true, true)
            else Vk.scanUnclippedAux insts (Vk.widenScissor sc1 sc2 clip) clip (idx + 1) rem (s + 1)
              (true && Vk.rectInside insts[idx].dst clip)
          else (s, true, true) := rfl
    rw [hstep2] at hok ⊢
    rw [hstepW]
    by_cases h : idx < insts.size
    · simp only [h, ↓reduceDIte] at hok ⊢
      by_cases hr2 : (!Vk.rectInside insts[idx].dst sc2) = true
      · simp [hr2] at hok
      · simp only [hr2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hin2 : Vk.rectInside insts[idx].dst sc2 = true := by
          revert hr2; cases Vk.rectInside insts[idx].dst sc2 <;> simp
        have hwiden :
            Vk.rectInside insts[idx].dst (Vk.widenScissor sc1 sc2 clip) =
              Vk.rectInside insts[idx].dst clip :=
          rectInside_widenScissor_iff_inside_clip_right insts[idx].dst sc1 sc2 clip hin2
        have hok0 : (Vk.scanUnclippedAux insts sc2 clip (idx + 1) rem 0 true).2.2 = false := by
          rw [scanUnclippedAux_clipped_indep insts sc2 rem (idx + 1) clip clip 0 1 true
            (true && Vk.rectInside insts[idx].dst clip)]
          exact hok
        rw [scanUnclippedAux_unclipped_eval insts sc2 clip rem (idx + 1) 1
          (true && Vk.rectInside insts[idx].dst clip) hok0]
        simp only [hwiden, Bool.true_and]
        by_cases hrc : Vk.rectInside insts[idx].dst clip = true
        · simp only [hrc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          have ih := scanUnclippedAux_widen_right insts sc1 sc2 clip rem (idx + 1) (s + 1) hok0
          by_cases hrest : (Vk.scanUnclippedAux insts sc2 clip (idx + 1) rem 0 true).2.1 = true
          · simp only [hrest, ↓reduceIte] at ih ⊢
            rw [ih]
            exact Prod.ext (by omega) rfl
          · simp only [hrest, Bool.false_eq_true, ↓reduceIte] at ih ⊢
            exact ih
        · have hrcf : Vk.rectInside insts[idx].dst clip = false :=
            Bool.eq_false_iff.mpr hrc
          simp [hrcf]
    · simp [h] at hok

/-- State invariant connecting `(acc, topScanned, topInClip, topClipped)` in `Vk.coalesceDrawOpFastStep`
to `Vk.scanUnclippedAux` over `acc.back?` (`W10-4`). -/
def CoalesceFastInv (insts : Array Vk.GpuPrimRecord) (clip : Rect)
    (st : Array Vk.RenderOp × Nat × Bool × Bool) : Prop :=
  match st.1.back? with
  | some (.drawBatch f1 c1 sc1) =>
    if st.2.2.2 then
      (Vk.scanUnclippedAux insts sc1 clip f1 c1 0 true).2.2 = true
    else
      st.2.1 ≤ c1 ∧
      Vk.scanUnclippedAux insts sc1 clip f1 st.2.1 0 true = (st.2.1, st.2.2.1, false)
  | _ => True

private theorem array_back?_push_eq {α : Type} (a : Array α) (x : α) :
    (a.push x).back? = some x := by
  simp [Array.back?]

private theorem coalesceFastInv_fresh_push (insts : Array Vk.GpuPrimRecord) (clip : Rect)
    (acc : Array Vk.RenderOp) (op : Vk.RenderOp) :
    CoalesceFastInv insts clip (acc.push op, 0, true, false) := by
  unfold CoalesceFastInv
  dsimp only
  rw [array_back?_push_eq]
  cases op <;> simp [Vk.scanUnclippedAux]

/-- Single-step lockstep simulation: `Vk.coalesceDrawOpFastStep` produces the exact same `Array RenderOp`
as `Vk.coalesceDrawOpRefStep` and preserves `CoalesceFastInv`. -/
theorem coalesceDrawOpFastStep_sim (insts : Array Vk.GpuPrimRecord) (clip : Rect)
    (st : Array Vk.RenderOp × Nat × Bool × Bool) (op : Vk.RenderOp)
    (hinv : CoalesceFastInv insts clip st) :
    (Vk.coalesceDrawOpFastStep insts clip st op).1 =
      Vk.coalesceDrawOpRefStep insts clip st.1 op ∧
    CoalesceFastInv insts clip (Vk.coalesceDrawOpFastStep insts clip st op) := by
  rcases st with ⟨acc, topScanned, topInClip, topClipped⟩
  cases op with
  | layerPush slot cl =>
    exact ⟨rfl, coalesceFastInv_fresh_push insts clip acc _⟩
  | layerPop slot cl compIdx =>
    exact ⟨rfl, coalesceFastInv_fresh_push insts clip acc _⟩
  | backdropBlur sigma =>
    exact ⟨rfl, coalesceFastInv_fresh_push insts clip acc _⟩
  | shadow mx my mw mh sigma maskIdx compIdx sc =>
    exact ⟨rfl, coalesceFastInv_fresh_push insts clip acc _⟩
  | drawBatch f2 c2 sc2 =>
    unfold Vk.coalesceDrawOpFastStep Vk.coalesceDrawOpRefStep
    dsimp only
    cases hback : acc.back? with
    | none =>
      exact ⟨rfl, coalesceFastInv_fresh_push insts clip acc _⟩
    | some prev =>
      cases prev with
      | layerPush _ _ | layerPop _ _ _ | backdropBlur _ | shadow _ _ _ _ _ _ _ _ =>
        exact ⟨rfl, coalesceFastInv_fresh_push insts clip acc _⟩
      | drawBatch f1 c1 sc1 =>
        unfold CoalesceFastInv at hinv
        dsimp only at hinv
        rw [hback] at hinv
        dsimp only at hinv
        unfold Vk.tryMergeDraws
        by_cases hne : (f1 + c1 != f2) = true
        · simp only [hne, ↓reduceIte]
          exact ⟨trivial, coalesceFastInv_fresh_push insts clip acc _⟩
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hf2 : f1 + c1 = f2 := by
            revert hne; simp
          by_cases hsame : (sc1 == sc2) = true
          · simp only [hsame, Bool.true_or, ↓reduceIte]
            refine ⟨trivial, ?_⟩
            unfold CoalesceFastInv
            dsimp only
            rw [array_back?_push_eq acc.pop]
            by_cases htc : topClipped = true
            · simp only [htc, ↓reduceIte] at hinv ⊢
              have hsp := scanUnclippedAux_split insts sc1 clip c1 c2 f1 0 true
              dsimp only at hsp
              rw [hsp, hinv]
              simp
            · simp only [htc, Bool.false_eq_true, ↓reduceIte] at hinv ⊢
              exact ⟨by omega, hinv.2⟩
          · simp only [hsame, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            have hscan1 :
                (!(if topClipped || decide (topScanned ≥ c1) then (topScanned, topInClip, topClipped)
                   else Vk.scanUnclippedAux insts sc1 clip (f1 + topScanned) (c1 - topScanned)
                     topScanned topInClip).2.2 && decide (c1 > 0)) =
                  Vk.batchUnclipped insts f1 c1 sc1 ∧
                ((!(if topClipped || decide (topScanned ≥ c1) then (topScanned, topInClip, topClipped)
                    else Vk.scanUnclippedAux insts sc1 clip (f1 + topScanned) (c1 - topScanned)
                      topScanned topInClip).2.2 && decide (c1 > 0)) = true →
                  (if topClipped || decide (topScanned ≥ c1) then (topScanned, topInClip, topClipped)
                   else Vk.scanUnclippedAux insts sc1 clip (f1 + topScanned) (c1 - topScanned)
                     topScanned topInClip).2.1 =
                    (Vk.scanUnclippedAux insts sc1 clip f1 c1 0 true).2.1 ∧
                  (Vk.scanUnclippedAux insts sc1 clip f1 c1 0 true).2.2 = false) := by
              by_cases htc : topClipped = true
              · simp only [htc, ↓reduceIte] at hinv
                rw [batchUnclipped_eq_proj,
                  ← scanUnclippedAux_clipped_indep insts sc1 c1 f1 clip sc1 0 0 true true, hinv]
                simp [htc]
              · simp only [htc, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hinv ⊢
                rcases hinv with ⟨hle, hpre⟩
                have hfull :
                    Vk.scanUnclippedAux insts sc1 clip f1 c1 0 true =
                      Vk.scanUnclippedAux insts sc1 clip (f1 + topScanned) (c1 - topScanned)
                        topScanned topInClip := by
                  have hsp := scanUnclippedAux_split insts sc1 clip topScanned (c1 - topScanned) f1 0 true
                  dsimp only at hsp
                  have hc1 : topScanned + (c1 - topScanned) = c1 := by omega
                  rw [hc1, hpre] at hsp
                  simpa using hsp
                by_cases hge : decide (topScanned ≥ c1) = true
                · simp only [hge, ↓reduceIte]
                  have heq : topScanned = c1 := by
                    have hge' : topScanned ≥ c1 := of_decide_eq_true hge
                    omega
                  subst heq
                  rw [batchUnclipped_eq_proj,
                    ← scanUnclippedAux_clipped_indep insts sc1 topScanned f1 clip sc1 0 0 true true,
                    hpre]
                  simp
                · simp only [hge, Bool.false_eq_true, ↓reduceIte]
                  rw [batchUnclipped_eq_proj,
                    ← scanUnclippedAux_clipped_indep insts sc1 c1 f1 clip sc1 0 0 true true,
                    ← hfull]
                  refine ⟨rfl, ?_⟩
                  intro hok1
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok1
                  exact ⟨rfl, hok1.1⟩
            generalize hp1 :
              (if topClipped || decide (topScanned ≥ c1) then (topScanned, topInClip, topClipped)
               else Vk.scanUnclippedAux insts sc1 clip (f1 + topScanned) (c1 - topScanned)
                 topScanned topInClip) = p1 at hscan1 ⊢
            rcases p1 with ⟨scn1, inClip1, clipped1⟩
            rcases hscan1 with ⟨hd1Eq, hd1Props⟩
            dsimp only at hd1Eq hd1Props ⊢
            by_cases hd1 : Vk.batchUnclipped insts f1 c1 sc1 = true
            · have hd1Fast : (!clipped1 && decide (c1 > 0)) = true := by
                rw [hd1Eq]; exact hd1
              rcases hd1Props hd1Fast with ⟨hin1Eq, hclip1False⟩
              simp only [hd1Fast, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1, Bool.true_and]
              have hd2Eq := batchUnclippedBoth_fst_eq_batchUnclipped insts f2 c2 sc2 clip
              rcases hb2 : Vk.batchUnclippedBoth insts f2 c2 sc2 clip with ⟨d2Ok, d2InClip⟩
              have hd2OkEq : d2Ok = Vk.batchUnclipped insts f2 c2 sc2 := by
                rw [← hd2Eq, hb2]
              by_cases hd2 : Vk.batchUnclipped insts f2 c2 sc2 = true
              · have hd2True : d2Ok = true := by rw [hd2OkEq]; exact hd2
                subst hd2True
                simp only [hd2, ↓reduceIte]
                have hclip2False :
                    (Vk.scanUnclippedAux insts sc2 clip f2 c2 0 true).2.2 = false := by
                  have hproj := batchUnclippedBoth_eq_proj insts f2 c2 sc2 clip
                  rw [hb2] at hproj
                  have hfst : true = (!(Vk.scanUnclippedAux insts sc2 clip f2 c2 0 true).2.2 &&
                      decide (c2 > 0)) := congrArg Prod.fst hproj
                  have hfst' := hfst.symm
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfst'
                  exact hfst'.1
                have hd2InClipEq :
                    d2InClip = (Vk.scanUnclippedAux insts sc2 clip f2 c2 0 true).2.1 := by
                  have hproj := batchUnclippedBoth_eq_proj insts f2 c2 sc2 clip
                  rw [hb2] at hproj
                  have hfst : true = (!(Vk.scanUnclippedAux insts sc2 clip f2 c2 0 true).2.2 &&
                      decide (c2 > 0)) := congrArg Prod.fst hproj
                  have hsnd := congrArg Prod.snd hproj
                  dsimp only at hsnd
                  rw [← hfst, Bool.true_and] at hsnd
                  exact hsnd
                have hspW := scanUnclippedAux_split insts (Vk.widenScissor sc1 sc2 clip) clip
                  c1 c2 f1 0 true
                dsimp only at hspW
                rw [hf2] at hspW
                have hwL := scanUnclippedAux_widen_left insts sc1 sc2 clip c1 f1 0 hclip1False
                have hwR := scanUnclippedAux_widen_right insts sc1 sc2 clip c2 f2 c1 hclip2False
                by_cases hboth : (inClip1 && d2InClip) = true
                · simp only [hboth, ↓reduceIte]
                  refine ⟨trivial, ?_⟩
                  unfold CoalesceFastInv
                  dsimp only
                  rw [array_back?_push_eq acc.pop]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  refine ⟨Nat.le_refl _, ?_⟩
                  rw [hin1Eq, hd2InClipEq, Bool.and_eq_true] at hboth
                  simp only [hboth.1, ↓reduceIte, Nat.zero_add] at hwL
                  simp only [hboth.2, ↓reduceIte] at hwR
                  rw [hspW, hwL]
                  simpa using hwR
                · simp only [hboth, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨trivial, ?_⟩
                  unfold CoalesceFastInv
                  dsimp only
                  rw [array_back?_push_eq acc.pop]
                  simp only [↓reduceIte]
                  rw [hin1Eq, hd2InClipEq] at hboth
                  by_cases hc1In : (Vk.scanUnclippedAux insts sc1 clip f1 c1 0 true).2.1 = true
                  · have hc2In : (Vk.scanUnclippedAux insts sc2 clip f2 c2 0 true).2.1 = false := by
                      revert hboth; simp [hc1In]
                    simp only [hc1In, ↓reduceIte, Nat.zero_add] at hwL
                    simp only [hc2In, Bool.false_eq_true, ↓reduceIte] at hwR
                    rw [hspW, hwL]
                    simpa using hwR
                  · simp only [hc1In, Bool.false_eq_true, ↓reduceIte] at hwL
                    rw [hspW, hwL]
                    simp
              · have hd2False : d2Ok = false := by
                  rw [hd2OkEq]; exact Bool.eq_false_iff.mpr hd2
                subst hd2False
                simp only [hd2, Bool.false_eq_true, ↓reduceIte]
                refine ⟨trivial, ?_⟩
                unfold CoalesceFastInv
                dsimp only
                rw [array_back?_push_eq]
                by_cases hgt : decide (c2 > 0) = true
                · simp only [hgt, ↓reduceIte]
                  have hproj := batchUnclippedBoth_eq_proj insts f2 c2 sc2 clip
                  rw [hb2] at hproj
                  have hfst : false = (!(Vk.scanUnclippedAux insts sc2 clip f2 c2 0 true).2.2 &&
                      decide (c2 > 0)) := congrArg Prod.fst hproj
                  revert hfst
                  cases (Vk.scanUnclippedAux insts sc2 clip f2 c2 0 true).2.2 <;> simp [hgt]
                · simp [hgt, Vk.scanUnclippedAux]
            · have hd1Fast : (!clipped1 && decide (c1 > 0)) = false := by
                rw [hd1Eq]; exact Bool.eq_false_iff.mpr hd1
              simp only [hd1Fast, Bool.not_false, ↓reduceIte, hd1, Bool.false_and]
              exact ⟨rfl, coalesceFastInv_fresh_push insts clip acc _⟩

private theorem foldl_coalesceDrawOpFastStep_sim (insts : Array Vk.GpuPrimRecord) (clip : Rect) :
    ∀ (ops : List Vk.RenderOp) (st : Array Vk.RenderOp × Nat × Bool × Bool),
      CoalesceFastInv insts clip st →
      (ops.foldl (Vk.coalesceDrawOpFastStep insts clip) st).1 =
        ops.foldl (Vk.coalesceDrawOpRefStep insts clip) st.1
  | [], _, _ => rfl
  | op :: rest, st, hinv => by
    rcases coalesceDrawOpFastStep_sim insts clip st op hinv with ⟨heq, hinv'⟩
    simp only [List.foldl_cons, ← heq]
    exact foldl_coalesceDrawOpFastStep_sim insts clip rest
      (Vk.coalesceDrawOpFastStep insts clip st op) hinv'

/-- **Universal Equivalence Theorem (`W10-4`)**: For ALL `insts`, `ops`, and `activeClip` (arbitrary
unbounded scenes), single-pass `O(N)` `Vk.coalesceDrawOps` produces the exact same `Array RenderOp`
as quadratic `Vk.coalesceDrawOpsQuadraticRef`. -/
theorem coalesceDrawOps_eq_quadraticRef
    (insts : Array Vk.GpuPrimRecord) (ops : Array Vk.RenderOp)
    (activeClip : Rect := ⟨0, 0, 0, 0⟩) :
    Vk.coalesceDrawOps insts ops activeClip =
      Vk.coalesceDrawOpsQuadraticRef insts ops activeClip := by
  unfold Vk.coalesceDrawOps Vk.coalesceDrawOpsQuadraticRef
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact foldl_coalesceDrawOpFastStep_sim insts (Vk.effectiveCoalesceClip insts activeClip)
    ops.toList (#[], 0, true, false) trivial

/-- Buggy `O(N)` coalescer mutant (`W10-4`): treats a widened scissor union as universally unclipped
(`topOk := true`) without checking `inClip1 && d2InClip` against `activeClip`, causing a third
adjacent draw to widen over an `activeClip`-clipped batch and leak clipped geometry! -/
def buggyCoalesceIgnoreActiveClip (insts : Array Vk.GpuPrimRecord) (ops : Array Vk.RenderOp)
    (activeClip : Rect) : Array Vk.RenderOp :=
  let clip := Vk.effectiveCoalesceClip insts activeClip
  (ops.foldl (fun (st : Array Vk.RenderOp × Bool) op =>
    let (acc, topOk) := st
    match op with
    | .drawBatch f2 c2 sc2 =>
      match acc.back? with
      | some (.drawBatch f1 c1 sc1) =>
        if f1 + c1 != f2 then (acc.push op, Vk.batchUnclipped insts f2 c2 sc2)
        else if sc1 == sc2 then (acc.pop.push (.drawBatch f1 (c1 + c2) sc1), topOk)
        else if topOk && Vk.batchUnclipped insts f2 c2 sc2 then
          (acc.pop.push (.drawBatch f1 (c1 + c2) (Vk.widenScissor sc1 sc2 clip)), true)
        else (acc.push op, Vk.batchUnclipped insts f2 c2 sc2)
      | _ => (acc.push op, Vk.batchUnclipped insts f2 c2 sc2)
    | other => (acc.push other, false)) (#[], false)).1

theorem mutant_w10_4_unclipped_flag_ignoring_activeClip_merges_overflowing_scissor_chain :
    let mkInst (r c : Rect) : Vk.GpuPrimRecord :=
      { dst := r, uv := ⟨0, 0, 0, 0⟩, clip := c, radii := (0, 0, 0, 0),
        colorRGBA := 0xFFFFFFFF, kind := 0 }
    let sc1 : Rect := ⟨10, 10, 40, 20⟩
    let sc2 : Rect := ⟨60, 10, 40, 20⟩
    let sc3 : Rect := ⟨15, 30, 30, 15⟩
    let tightClip : Rect := ⟨0, 0, 90, 50⟩
    let insts : Array Vk.GpuPrimRecord := #[
      mkInst ⟨12, 12, 20, 10⟩ sc1,
      mkInst ⟨64, 12, 30, 10⟩ sc2,
      mkInst ⟨20, 32, 20, 10⟩ sc3
    ]
    let ops : Array Vk.RenderOp := #[
      .drawBatch 0 1 sc1,
      .drawBatch 1 1 sc2,
      .drawBatch 2 1 sc3
    ]
    (buggyCoalesceIgnoreActiveClip insts ops tightClip).size = 1 ∧
    (Vk.coalesceDrawOps insts ops tightClip).size = 2 ∧
    Vk.coalesceDrawOps insts ops tightClip =
      Vk.coalesceDrawOpsQuadraticRef insts ops tightClip ∧
    buggyCoalesceIgnoreActiveClip insts ops tightClip ≠
      Vk.coalesceDrawOps insts ops tightClip := by
  decide

/-! ## 2. Mid-Query `CommandPalette` Caret, Paste Normalization & Atomic `applyImeBatch` (`W10-1`) -/

def isCleanSingleLineChar (c : Char) : Bool :=
  c.toNat ≥ 0x20 && c.toNat != 0x7f && c != '\r' && c != '\n' && c != '\t'

/-- Every character produced by `PaletteState.normalizePaletteChars` is printable single-line text
with zero CR, LF, Tab, C0, or DEL control bytes (`W10-1`). -/
theorem normalizePaletteChars_all_clean :
    ∀ (cs : List Char),
      (PaletteState.normalizePaletteChars cs).all isCleanSingleLineChar = true
  | [] => rfl
  | c :: rest => by
    unfold PaletteState.normalizePaletteChars
    have ih := normalizePaletteChars_all_clean rest
    by_cases hcr : (c == '\r') = true
    · simp only [hcr, ↓reduceIte]
      cases rest with
      | nil => decide
      | cons d ds =>
        by_cases hnl : (d == '\n') = true
        · simp only [hnl, ↓reduceIte]; exact ih
        · simp only [hnl, Bool.false_eq_true, ↓reduceIte, List.all_cons, ih]; decide
    · simp only [hcr, Bool.false_eq_true, ↓reduceIte]
      by_cases hltb : (c == '\n' || c == '\t') = true
      · simp only [hltb, ↓reduceIte, List.all_cons, ih]; decide
      · simp only [hltb, Bool.false_eq_true, ↓reduceIte]
        by_cases hok : (decide (c.toNat ≥ 0x20) && (c.toNat != 0x7f)) = true
        · simp only [hok, ↓reduceIte, List.all_cons, ih, Bool.and_true]
          have hnr : c ≠ '\r' := fun h => by subst h; simp at hok
          have hnn : c ≠ '\n' := fun h => by subst h; simp at hok
          have hnt : c ≠ '\t' := fun h => by subst h; simp at hok
          simp only [isCleanSingleLineChar, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok ⊢
          exact ⟨⟨⟨⟨hok.1, hok.2⟩, hnr⟩, hnn⟩, hnt⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact ih

/-- `PaletteState.effectiveCursor` is always bounded by `st.query.length` and snapped to a valid
UAX #29 extended-grapheme boundary (`W10-1`). -/
theorem palette_effectiveCursor_bounded_and_grapheme_aligned (st : PaletteState) :
    let arr := st.query.toList.toArray
    st.effectiveCursor ≤ st.query.length ∧
    isGraphemeBoundaryAt arr st.effectiveCursor = true := by
  dsimp only
  unfold PaletteState.effectiveCursor
  have hsz : st.query.toList.toArray.size = st.query.length := by
    simp [List.size_toArray, String.length_toList]
  refine ⟨?_, snapToGraphemeStart_is_boundary _ _⟩
  rw [← hsz]
  exact Nat.le_trans (snapToGraphemeStart_le_min _ _) (Nat.min_le_right _ _)

private theorem palette_clickAtPx_selectedAll_and_query (st : PaletteState)
    (relXPx : Int) (queryWSub : SubPx) (hopen : st.isOpen = true) :
    (st.clickAtPx relXPx queryWSub).selectedAll = false ∧
    (st.clickAtPx relXPx queryWSub).query = st.query := by
  unfold PaletteState.clickAtPx
  simp only [hopen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hemp : st.query.toList.toArray.isEmpty = true
  · simp [hemp]
  · simp [hemp]

/-- `PaletteState.clickAtPx` on an open palette clears `selectedAll`, preserves `query`, and lands
`effectiveCursor` on a valid UAX #29 extended-grapheme boundary (`W10-1`). -/
theorem palette_clickAtPx_clears_selectedAll_and_grapheme_aligned (st : PaletteState)
    (relXPx : Int) (queryWSub : SubPx) (hopen : st.isOpen = true) :
    let next := st.clickAtPx relXPx queryWSub
    let arr := next.query.toList.toArray
    next.selectedAll = false ∧
    next.query = st.query ∧
    next.effectiveCursor ≤ next.query.length ∧
    isGraphemeBoundaryAt arr next.effectiveCursor = true := by
  dsimp only
  rcases palette_clickAtPx_selectedAll_and_query st relXPx queryWSub hopen with ⟨hsel, hq⟩
  rcases palette_effectiveCursor_bounded_and_grapheme_aligned (st.clickAtPx relXPx queryWSub) with
    ⟨hle, hbnd⟩
  exact ⟨hsel, hq, hle, hbnd⟩

/-- Mid-query word jump, insertion, and forward word-delete reproducer (`W10-1`). -/
theorem palette_mid_query_word_edit_suite :
    let p0 : PaletteState := { isOpen := true, query := "ab cd" }
    let p1 := (p0.onKey #[] 0xff51 2).1
    let p2 := p1.insertText "x "
    let p3 := (p2.onKey #[] 0xffff 2).1
    p1.cursor = some 3 ∧
    p1.effectiveCursor = 3 ∧
    p2.query = "ab x cd" ∧
    p2.cursor = some 5 ∧
    p3.query = "ab x " ∧
    p3.cursor = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CRLF/Tab paste normalization and proportional `clickAtPx` reproducer (`W10-1`). -/
theorem palette_paste_and_click_suite :
    let pPaste := ({ isOpen := true } : PaletteState).insertText "a\r\nb\tc"
    let pClick := ({ isOpen := true, query := "iiiW" } : PaletteState).clickAtPx 14 (pxToSub 80)
    pPaste.query = "a b c" ∧
    pClick.selectedAll = false ∧
    pClick.effectiveCursor = 3 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Atomic UTF-8 `applyImeBatch` surrounding-text deletion on `PaletteState` and `InlineRenameState` (`W10-1`). -/
theorem palette_and_rename_ime_surrounding_delete_suite :
    let pIme0 : PaletteState := { isOpen := true, query := "aéb", cursor := some 2 }
    let pIme1 := pIme0.applyImeBatch 2 0 "e" "´"
    let irIme0 : InlineRenameState := {
      rowId := "r", original := "a界z", text := "a界z", cursor := 2, selectAll := false }
    let irIme1 := irIme0.applyImeBatch 3 0 "é" ""
    pIme1.query = "aeb" ∧
    pIme1.cursor = some 2 ∧
    pIme1.preedit = "´" ∧
    irIme1.text = "aéz" ∧
    irIme1.cursor = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Quorum-hardened cap & IME selection splice guarantees (`W10-1-F1`/`F2`/`F3`):
1. Universal length bound: `(PaletteState.capInsertedChars cap existingLen clean).length ≤ cap - existingLen`;
2. Universal zalgo non-collapse (`W10-1-F1`): for every `cap > 0` and non-empty `clean`,
   `PaletteState.capInsertedChars cap 0 clean ≠ []`;
3. Universal at-cap preservation (`W10-1-F2`): when `existingLen ≥ cap`, `capInsertedChars = []`;
4. `applyImeBatch` with `delBefore > 0` while `selectedAll = true` replaces the entire selection consistently. -/
theorem capInsertedChars_length_le_remaining (cap existingLen : Nat) (clean : List Char) :
    (PaletteState.capInsertedChars cap existingLen clean).length ≤ cap - existingLen := by
  unfold PaletteState.capInsertedChars
  by_cases hex : existingLen ≥ cap
  · simp [hex]
  · simp only [hex, ↓reduceIte]
    by_cases hfit : clean.toArray.size ≤ cap - existingLen
    · simp only [hfit, ↓reduceIte]
      simpa using hfit
    · simp only [hfit, ↓reduceIte]
      by_cases hzero : (snapToGraphemeStart clean.toArray (cap - existingLen) == 0) = true
      · simp only [hzero, ↓reduceIte, List.length_take]
        exact Nat.min_le_left _ _
      · simp only [hzero, Bool.false_eq_true, ↓reduceIte, List.length_take]
        have hsn : snapToGraphemeStart clean.toArray (cap - existingLen) ≤ cap - existingLen :=
          Nat.le_trans (snapToGraphemeStart_le_min _ _) (Nat.min_le_left _ _)
        exact Nat.le_trans (Nat.min_le_left _ _) hsn

theorem capInsertedChars_nonempty_of_zero_existing (cap : Nat) (clean : List Char)
    (hcap : cap > 0) (hclean : clean ≠ []) :
    PaletteState.capInsertedChars cap 0 clean ≠ [] := by
  unfold PaletteState.capInsertedChars
  have hnotGe : ¬ (0 ≥ cap) := by omega
  simp only [hnotGe, ↓reduceIte, Nat.sub_zero]
  by_cases hfit : clean.toArray.size ≤ cap
  · simp only [hfit, ↓reduceIte]
    exact hclean
  · simp only [hfit, ↓reduceIte]
    cases clean with
    | nil => exact absurd rfl hclean
    | cons c cs =>
      by_cases hzero : (snapToGraphemeStart (c :: cs).toArray cap == 0) = true
      · simp only [hzero, ↓reduceIte]
        cases cap with
        | zero => omega
        | succ k => simp
      · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
        have hne0 : snapToGraphemeStart (c :: cs).toArray cap ≠ 0 := fun h =>
          hzero (beq_iff_eq.mpr h)
        cases hsn : snapToGraphemeStart (c :: cs).toArray cap with
        | zero => exact absurd hsn hne0
        | succ k => simp

theorem palette_zalgo_cap_and_selectedAll_ime_splice_suite :
    let zalgo6 := List.replicate 6 '\u0301'
    let pSelIme := ({ isOpen := true, query := "hello", selectedAll := true } : PaletteState).applyImeBatch 1 0 "x" ""
    let irSelIme := ({ rowId := "r", original := "hello", text := "hello", cursor := 5, selectAll := true } :
      InlineRenameState).applyImeBatch 1 0 "x" ""
    (PaletteState.capInsertedChars 4 0 zalgo6).length = 4 ∧
    PaletteState.capInsertedChars 4 4 ['\u0301'] = [] ∧
    pSelIme.query = "x" ∧
    irSelIme.text = "x" := by
  decide

/-- Pre-Wave-10 buggy `CommandPalette` reducer (`W10-1`): `Ctrl+Left` leaves the caret pinned at the
end of `st.query`, `insertText` always appends `ins` at the end, and multiline paste strips `\r`/`\n`/`\t`
instead of normalizing them to spaces. -/
def buggyAppendOnlyPaletteEdit (st : PaletteState) (ins rawPaste : String) : String × String :=
  let cleanIns := String.ofList (ins.toList.filter fun c => c.toNat ≥ 0x20 && c.toNat != 0x7f)
  let cleanDrop := String.ofList (rawPaste.toList.filter fun c => c.toNat ≥ 0x20 && c.toNat != 0x7f)
  (st.query ++ cleanIns, cleanDrop)

theorem mutant_w10_1_append_only_palette_corrupts_mid_query_edit_and_merges_multiline_paste :
    let st0 : PaletteState := { isOpen := true, query := "ab cd" }
    let bad := buggyAppendOnlyPaletteEdit st0 "x " "a\r\nb\tc"
    let p1 := (st0.onKey #[] 0xff51 2).1
    let goodMid := (p1.insertText "x ").query
    let goodPaste := (({ isOpen := true } : PaletteState).insertText "a\r\nb\tc").query
    bad.1 = "ab cdx " ∧
    goodMid = "ab x cd" ∧
    bad.1 ≠ goodMid ∧
    bad.2 = "abc" ∧
    goodPaste = "a b c" ∧
    bad.2 ≠ goodPaste := by
  decide

/-! ## 3. 2-Generation Zero-Allocation `GlyphAtlasCache` Resolved-Run Cache (`W10-2`) -/

/-- Steady-state young-generation hit (`ac.resolvedMap.get? rkey = some cachedRun`, `cap > 0`) leaves
both `resolvedMap` and `resolvedPrevMap` untouched (`0` map mutations), increments `shapeHits` by `1`,
and re-applies `style` onto the cached run (`W10-2`). -/
theorem lookupResolvedRun_young_hit_zero_mutation_and_reapplies_style (ac : Text.GlyphAtlasCache)
    (rkey : Text.ResolvedRunKey) (style : TextStyle) (cachedRun : InlineRun) (cap : Nat)
    (hcap : cap > 0) (hhit : ac.resolvedMap.get? rkey = some cachedRun) :
    (ac.lookupResolvedRun rkey style cap).map
      (fun p => (p.1.shapeHits, p.1.resolvedMap.size, p.1.resolvedPrevMap.size, p.2)) =
      some (ac.shapeHits + 1, ac.resolvedMap.size, ac.resolvedPrevMap.size,
        { cachedRun with style := style }) := by
  have hc0 : ¬ (cap == 0) = true := by
    intro hz
    have : cap = 0 := beq_iff_eq.mp hz
    omega
  unfold Text.GlyphAtlasCache.lookupResolvedRun Text.GlyphAtlasCache.lookupTwoGenMap
  simp only [hc0, Bool.false_eq_true, ↓reduceIte]
  rw [hhit]
  rfl

/-- `GlyphAtlasCache.insertResolvedRun` with `cap = 0` clears both `resolvedMap` and `resolvedPrevMap`. -/
theorem insertResolvedRun_zero_cap_clears (ac : Text.GlyphAtlasCache)
    (rkey : Text.ResolvedRunKey) (run : InlineRun) :
    let ac' := ac.insertResolvedRun rkey run 0
    ac'.resolvedMap.isEmpty = true ∧
    ac'.resolvedPrevMap.isEmpty = true := by
  unfold Text.GlyphAtlasCache.insertResolvedRun Text.GlyphAtlasCache.insertTwoGenMap
  simp

/-- Universal capacity invariant (`W10-2`): whenever `young.size ≤ cap` and `old.size ≤ cap`,
`Text.GlyphAtlasCache.insertTwoGenMap cap young old key val` preserves `young'.size ≤ cap` and
`old'.size ≤ cap` across every in-place update, growth step, and generation rollover. -/
theorem insertTwoGenMap_size_le_cap
    {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (cap : Nat) (young old : Std.HashMap α β) (key : α) (val : β)
    (hy : young.size ≤ cap) (ho : old.size ≤ cap) :
    let (young', old') := Text.GlyphAtlasCache.insertTwoGenMap cap young old key val
    young'.size ≤ cap ∧ old'.size ≤ cap := by
  dsimp only
  unfold Text.GlyphAtlasCache.insertTwoGenMap
  by_cases hc0 : (cap == 0) = true
  · simp [hc0]
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
    have hpos : cap ≥ 1 := by
      have hne : cap ≠ 0 := fun h => hc0 (beq_iff_eq.mpr h)
      omega
    by_cases hmem : young.contains key = true
    · simp only [hmem, Bool.true_or, ↓reduceIte]
      have hmem' : key ∈ young := Std.HashMap.mem_iff_contains.mpr hmem
      simp [Std.HashMap.size_insert, hmem', hy, ho]
    · simp only [hmem, Bool.false_or]
      by_cases hlt : decide (young.size < cap) = true
      · simp only [hlt, ↓reduceIte]
        have hlt' : young.size < cap := of_decide_eq_true hlt
        have hsz : (young.insert key val).size ≤ young.size + 1 := Std.HashMap.size_insert_le
        exact ⟨by omega, ho⟩
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        have hsz : (({} : Std.HashMap α β).insert key val).size ≤ ({} : Std.HashMap α β).size + 1 :=
          Std.HashMap.size_insert_le
        simp only [Std.HashMap.size_empty, Nat.zero_add] at hsz
        exact ⟨by omega, hy⟩

/-- Pre-Wave-10 1-generation full-clear policy (`Kit/Shaper.lean:170` before `W10-2`): wipes every
cached entry to `{}` as soon as `rmap.size ≥ cap`. -/
def buggyInsertFullClear {α β : Type} [BEq α] [Hashable α] (cap : Nat)
    (rmap : Std.HashMap α β) (key : α) (val : β) : Std.HashMap α β :=
  let base := if rmap.size ≥ cap then ({} : Std.HashMap α β) else rmap
  base.insert key val

/-- Universal two-sided contract & mutant witness (`W10-2`): for **any** key type `α` (including
`Text.ResolvedRunKey` with `USize` pointers) and capacity `cap ≥ 2`, when `young` is at capacity
(`young.size ≥ cap`) containing a hot label `kHot` (`young.get? kHot = some vHot`) and a distinct
scrolling miss `kNew` (`young.contains kNew = false`, `kNew ≠ kHot`) arrives:
1. `insertTwoGenMap` rotates `old' = young` and `young' = {kNew ↦ vNew}` (`young'.size < cap`);
2. The very next `lookupTwoGenMap` on `kHot` **hits** (`some (vHot, ...)`) and promotes `kHot` back
   into the active young generation (`young''.get? kHot = some vHot`) without re-shaping;
3. Conversely, `buggyInsertFullClear` wipes `kHot` (`get? kHot = none ≠ some vHot`)! -/
theorem mutant_w10_2_full_clear_resolvedMap_wipes_hot_working_set_at_capacity
    {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (cap : Nat) (young old : Std.HashMap α β)
    (kHot kNew : α) (vHot vNew : β)
    (hcap : cap ≥ 2)
    (hfull : young.size ≥ cap)
    (hmissNew : young.contains kNew = false)
    (hne : kNew ≠ kHot)
    (hhot : young.get? kHot = some vHot) :
    let (young1, old1) := Text.GlyphAtlasCache.insertTwoGenMap cap young old kNew vNew
    let hitRes := Text.GlyphAtlasCache.lookupTwoGenMap cap young1 old1 kHot
    let badMap := buggyInsertFullClear cap young kNew vNew
    (hitRes.map Prod.fst) = some vHot ∧
    (hitRes.map (fun r => r.2.1.get? kHot)) = some (some vHot) ∧
    badMap.get? kHot = none ∧
    badMap.get? kHot ≠ (hitRes.map Prod.fst) := by
  dsimp only
  have hc0 : (cap == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hnotLt : ¬ (young.size < cap) := by omega
  have hrot :
      Text.GlyphAtlasCache.insertTwoGenMap cap young old kNew vNew =
        (({} : Std.HashMap α β).insert kNew vNew, young) := by
    unfold Text.GlyphAtlasCache.insertTwoGenMap
    simp [hc0, hmissNew, hnotLt]
  rw [hrot]
  dsimp only
  have hy1Miss : (({} : Std.HashMap α β).insert kNew vNew).get? kHot = none := by
    rw [Std.HashMap.get?_insert, beq_eq_false_iff_ne.mpr hne]
    simp
  have hy1Size : (({} : Std.HashMap α β).insert kNew vNew).size < cap := by
    have hsz : (({} : Std.HashMap α β).insert kNew vNew).size ≤ ({} : Std.HashMap α β).size + 1 :=
      Std.HashMap.size_insert_le
    simp only [Std.HashMap.size_empty, Nat.zero_add] at hsz
    omega
  have hlkp :
      Text.GlyphAtlasCache.lookupTwoGenMap cap (({} : Std.HashMap α β).insert kNew vNew) young kHot =
        some (vHot, (({} : Std.HashMap α β).insert kNew vNew).insert kHot vHot, young) := by
    unfold Text.GlyphAtlasCache.lookupTwoGenMap
    simp only [hc0, Bool.false_eq_true, ↓reduceIte, hy1Miss, hhot]
    unfold Text.GlyphAtlasCache.insertTwoGenMap
    simp [hc0, hy1Size]
  rw [hlkp]
  have hbad : (buggyInsertFullClear cap young kNew vNew).get? kHot = none := by
    unfold buggyInsertFullClear
    simp only [hfull, ↓reduceIte]
    exact hy1Miss
  refine ⟨rfl, ?_, hbad, ?_⟩
  · simp
  · rw [hbad]
    intro hcontra
    cases hcontra

/-! ## 4. Global Non-Adjacent Bidi / RTL Cluster Stop Uniqueness (`W10-3`) -/

theorem mem_dedupStopsByScalarAux_sub {seen : List Nat} {stops : List (Nat × SubPx)}
    {p : Nat × SubPx} (h : p ∈ InlineRenameState.dedupStopsByScalarAux seen stops) :
    p ∈ stops ∧ p.1 ∉ seen := by
  induction stops generalizing seen with
  | nil => simp [InlineRenameState.dedupStopsByScalarAux] at h
  | cons hd tl ih =>
    rcases hd with ⟨s, x⟩
    unfold InlineRenameState.dedupStopsByScalarAux at h
    by_cases hc : seen.contains s = true
    · simp only [hc, ↓reduceIte] at h
      rcases ih h with ⟨hmem, hnot⟩
      exact ⟨List.mem_cons_of_mem _ hmem, hnot⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      have hnotS : s ∉ seen := by
        intro hm
        exact hc (List.contains_iff_mem.mpr hm)
      rcases h with rfl | hrest
      · exact ⟨List.Mem.head _, hnotS⟩
      · rcases ih hrest with ⟨hmem, hnotCons⟩
        exact ⟨List.mem_cons_of_mem _ hmem, fun hm => hnotCons (List.mem_cons_of_mem _ hm)⟩

theorem dedupStopsByScalarAux_nodup_fst :
    ∀ (stops : List (Nat × SubPx)) (seen : List Nat),
      ((InlineRenameState.dedupStopsByScalarAux seen stops).map Prod.fst).Nodup
  | [], _ => by simp [InlineRenameState.dedupStopsByScalarAux]
  | (s, x) :: rest, seen => by
    unfold InlineRenameState.dedupStopsByScalarAux
    by_cases hc : seen.contains s = true
    · simp only [hc, ↓reduceIte]
      exact dedupStopsByScalarAux_nodup_fst rest seen
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, dedupStopsByScalarAux_nodup_fst rest (s :: seen)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hfst⟩
      rcases mem_dedupStopsByScalarAux_sub hp with ⟨_, hnot⟩
      exact hnot (by rw [hfst]; exact List.Mem.head _)

/-- Universal bidi stop contract (`W10-3`): `InlineRenameState.stopsFromShapedRunsBidi` produces
globally unique scalar boundaries (`List.Nodup`) where every stop is `≤ min chars.size winEnd` and
snapped to a valid UAX #29 extended-grapheme boundary. -/
theorem stopsFromShapedRunsBidi_nodup_and_grapheme_boundaries (chars : Array Char)
    (winStart : Nat) (baseX : SubPx) (runs : List InlineRun) (winEnd : Option Nat) :
    let stops := InlineRenameState.stopsFromShapedRunsBidi chars winStart baseX runs winEnd
    (stops.map Prod.fst).Nodup ∧
    ∀ p ∈ stops,
      p.1 ≤ min chars.size (winEnd.getD chars.size) ∧
      isGraphemeBoundaryAt chars p.1 = true := by
  dsimp only
  unfold InlineRenameState.stopsFromShapedRunsBidi
  refine ⟨dedupStopsByScalarAux_nodup_fst _ [], ?_⟩
  intro p hp
  rcases mem_dedupStopsByScalarAux_sub hp with ⟨hraw, _⟩
  exact stopsFromShapedRuns_all_grapheme_boundaries chars winStart baseX runs winEnd p hraw

/-- Two-sided mutant witness (`W10-3`): on a mixed RTL Hebrew + LTR `.md` filename (`"אבג.md"`,
`6` scalars) where HarfBuzz emits visual RTL glyph clusters `[2, 1, 0]` followed by LTR `[3, 4, 5]`
and a split/revisited RTL mark at cluster `2`, adjacent-only deduplication (`stopsFromShapedRuns`)
emits scalar `2` twice (`length = 8 > 7`), whereas `stopsFromShapedRunsBidi` emits each boundary
`{0, 1, 2, 3, 4, 5, 6}` at most once (`length = 7`, `Nodup`). -/
theorem mutant_w10_3_adjacent_only_dedup_emits_duplicate_bidi_scalar_stops :
    let chars := "אבג.md".toList.toArray
    let mkG (cid advPx : Nat) : ShapedGlyph :=
      { glyphId := cid + 10, cluster := cid, xAdvance := pxToSub advPx }
    let bidiRun : InlineRun := {
      glyphs := [mkG 2 8, mkG 1 8, mkG 0 8, mkG 2 0, mkG 3 4, mkG 4 9, mkG 5 8]
    }
    let adjStops := InlineRenameState.stopsFromShapedRuns chars 0 0 [bidiRun] none
    let bidiStops := InlineRenameState.stopsFromShapedRunsBidi chars 0 0 [bidiRun] none
    (adjStops.map Prod.fst).count 2 = 2 ∧
    (bidiStops.map Prod.fst).count 2 = 1 ∧
    adjStops.length = 8 ∧
    bidiStops.length = 7 ∧
    adjStops ≠ bidiStops := by
  decide

end LeanUI.Spec
