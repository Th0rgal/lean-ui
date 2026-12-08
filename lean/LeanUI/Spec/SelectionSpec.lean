import LeanUI.Kit.Selection
/-!
# SelectionSpec — Formal Contracts for `LeanUI.Kit.SelectionState` & `gridStep2D`

Covers plain-click exclusivity, Cmd/Ctrl-click toggle membership & cancellation, Shift-click
contiguous range endpoints/subset/index-contiguity & anchor stability, right-click inside
preservation vs outside auto-clear, Cut vs Copy dimming, Escape reset, visibility pruning
soundness, and 2D grid keyboard navigation bounds.
-/
namespace LeanUI.Kit.SelectionSpec

open LeanUI.Kit
open LeanUI.Kit.SelectionState

/-! ## Plain click & Toggle click -/

theorem plainClick_singleton {α : Type} [DecidableEq α] (st : SelectionState α) (id : α) :
    (st.plainClick id).selected = [id] ∧
      (st.plainClick id).primary = some id ∧
      (st.plainClick id).anchor = some id := by
  simp [SelectionState.plainClick]

theorem toggleClick_mem_iff {α : Type} [DecidableEq α] (st : SelectionState α) (id x : α) :
    x ∈ (st.toggleClick id).selected ↔
      (if x = id then id ∉ st.selected else x ∈ st.selected) := by
  unfold SelectionState.toggleClick
  by_cases hmem : id ∈ st.selected
  · simp only [hmem, ↓reduceIte, List.mem_filter, bne_iff_ne]
    by_cases hx : x = id
    · subst hx; simp [hmem]
    · simp [hx]
  · simp only [hmem, ↓reduceIte, List.mem_append, List.mem_singleton]
    by_cases hx : x = id
    · subst hx; simp [hmem]
    · simp [hx]

theorem toggleClick_twice_mem {α : Type} [DecidableEq α] (st : SelectionState α) (id x : α) :
    x ∈ ((st.toggleClick id).toggleClick id).selected ↔ x ∈ st.selected := by
  have h1 := toggleClick_mem_iff (st.toggleClick id) id x
  have h2 := toggleClick_mem_iff st id x
  have h3 := toggleClick_mem_iff st id id
  by_cases hx : x = id
  · subst hx
    rw [h1]
    simp only [↓reduceIte]
    rw [h3]
    simp only [↓reduceIte]
    by_cases hm : x ∈ st.selected <;> simp [hm]
  · rw [h1]
    simp only [hx, ↓reduceIte]
    rw [h2]
    simp only [hx, ↓reduceIte]

/-! ## Contiguous range & Shift-click -/

theorem mem_contiguousSlice_subset {α : Type} [DecidableEq α] (order : List α) (a b x : α)
    (hx : x ∈ contiguousSlice order a b) : x ∈ order := by
  unfold contiguousSlice at hx
  dsimp only at hx
  by_cases h1 : order.idxOf a < order.length ∧ order.idxOf b < order.length
  · have hcond : (decide (order.idxOf a < order.length) && decide (order.idxOf b < order.length)) = true := by
      simp [h1.1, h1.2]
    rw [hcond] at hx
    simp only [↓reduceIte] at hx
    exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
  · have hcond : (decide (order.idxOf a < order.length) && decide (order.idxOf b < order.length)) = false := by
      by_cases ha : order.idxOf a < order.length <;> by_cases hb : order.idxOf b < order.length
      · exact absurd ⟨ha, hb⟩ h1
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    rw [hcond] at hx
    by_cases hb : order.idxOf b < order.length
    · simp only [Bool.false_eq_true, ↓reduceIte, hb, List.mem_singleton] at hx
      subst hx
      exact List.idxOf_lt_length_iff.mp hb
    · simp [hb] at hx

private theorem getElem_mem_drop_take {α : Type} (l : List α) (lo len k : Nat)
    (hk1 : lo ≤ k) (hk2 : k < lo + len) (hk3 : k < l.length) :
    l[k] ∈ (l.drop lo).take len := by
  have hlen : k - lo < ((l.drop lo).take len).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have hget : ((l.drop lo).take len)[k - lo]'hlen = l[k]'hk3 := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [← hget]
  exact List.getElem_mem hlen

private theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, i, _, hi, _, _ => nomatch hi
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    rw [← heq] at hmem
    exact absurd hmem hnd'.1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    have hnd' := List.nodup_cons.mp hnd
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    rw [heq] at hmem
    exact absurd hmem hnd'.1
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_succ] at heq
    have := nodup_getElem_inj hnd'.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
    omega

theorem contiguousSlice_endpoints {α : Type} [DecidableEq α] (order : List α) (a b : α)
    (ha : a ∈ order) (hb : b ∈ order) :
    a ∈ contiguousSlice order a b ∧ b ∈ contiguousSlice order a b := by
  have hia : order.idxOf a < order.length := List.idxOf_lt_length_iff.mpr ha
  have hib : order.idxOf b < order.length := List.idxOf_lt_length_iff.mpr hb
  have hcond : (decide (order.idxOf a < order.length) && decide (order.idxOf b < order.length)) = true := by
    simp [hia, hib]
  unfold contiguousSlice
  dsimp only
  rw [hcond]
  simp only [↓reduceIte]
  have hgetA : order[order.idxOf a]'hia = a := List.getElem_idxOf hia
  have hgetB : order[order.idxOf b]'hib = b := List.getElem_idxOf hib
  have hloA : min (order.idxOf a) (order.idxOf b) ≤ order.idxOf a := Nat.min_le_left _ _
  have hloB : min (order.idxOf a) (order.idxOf b) ≤ order.idxOf b := Nat.min_le_right _ _
  have hhiA : order.idxOf a < min (order.idxOf a) (order.idxOf b) +
      (max (order.idxOf a) (order.idxOf b) - min (order.idxOf a) (order.idxOf b) + 1) := by
    by_cases hle : order.idxOf a ≤ order.idxOf b
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; omega
    · have hge : order.idxOf b ≤ order.idxOf a := Nat.le_of_not_le hle
      rw [Nat.min_eq_right hge, Nat.max_eq_left hge]; omega
  have hhiB : order.idxOf b < min (order.idxOf a) (order.idxOf b) +
      (max (order.idxOf a) (order.idxOf b) - min (order.idxOf a) (order.idxOf b) + 1) := by
    by_cases hle : order.idxOf a ≤ order.idxOf b
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; omega
    · have hge : order.idxOf b ≤ order.idxOf a := Nat.le_of_not_le hle
      rw [Nat.min_eq_right hge, Nat.max_eq_left hge]; omega
  refine ⟨?_, ?_⟩
  · have hmemA := getElem_mem_drop_take order
      (min (order.idxOf a) (order.idxOf b))
      (max (order.idxOf a) (order.idxOf b) - min (order.idxOf a) (order.idxOf b) + 1)
      (order.idxOf a) hloA hhiA hia
    rwa [hgetA] at hmemA
  · have hmemB := getElem_mem_drop_take order
      (min (order.idxOf a) (order.idxOf b))
      (max (order.idxOf a) (order.idxOf b) - min (order.idxOf a) (order.idxOf b) + 1)
      (order.idxOf b) hloB hhiB hib
    rwa [hgetB] at hmemB

/-- Exact index-level contiguity on duplicate-free ordered sequences (both 1D DFS trees and 2D grids):
`order[k]` belongs to `contiguousSlice order a b` iff `k` lies inclusively between `idxOf a` and `idxOf b`. -/
theorem contiguousSlice_index_iff {α : Type} [DecidableEq α] (order : List α)
    (hnodup : order.Nodup) (a b : α) (ha : a ∈ order) (hb : b ∈ order)
    (k : Nat) (hk : k < order.length) :
    order[k] ∈ contiguousSlice order a b ↔
      min (order.idxOf a) (order.idxOf b) ≤ k ∧ k ≤ max (order.idxOf a) (order.idxOf b) := by
  have hia : order.idxOf a < order.length := List.idxOf_lt_length_iff.mpr ha
  have hib : order.idxOf b < order.length := List.idxOf_lt_length_iff.mpr hb
  have hcond : (decide (order.idxOf a < order.length) && decide (order.idxOf b < order.length)) = true := by
    simp [hia, hib]
  constructor
  · intro hmem
    unfold contiguousSlice at hmem
    dsimp only at hmem
    rw [hcond] at hmem
    simp only [↓reduceIte] at hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, heq⟩
    simp only [List.length_take, List.length_drop] at hi
    rw [List.getElem_take, List.getElem_drop] at heq
    have hmax1 : min (order.idxOf a) (order.idxOf b) ≤ max (order.idxOf a) (order.idxOf b) :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
    have hmax2 : max (order.idxOf a) (order.idxOf b) < order.length :=
      Nat.max_lt.mpr ⟨hia, hib⟩
    have hi_le : i < max (order.idxOf a) (order.idxOf b) - min (order.idxOf a) (order.idxOf b) + 1 :=
      Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hbound : min (order.idxOf a) (order.idxOf b) + i < order.length := by omega
    have hinj := nodup_getElem_inj hnodup hbound hk heq
    omega
  · rintro ⟨hlo, hhi⟩
    unfold contiguousSlice
    dsimp only
    rw [hcond]
    simp only [↓reduceIte]
    have hmax1 : min (order.idxOf a) (order.idxOf b) ≤ max (order.idxOf a) (order.idxOf b) :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
    have hlt : k < min (order.idxOf a) (order.idxOf b) +
        (max (order.idxOf a) (order.idxOf b) - min (order.idxOf a) (order.idxOf b) + 1) := by omega
    exact getElem_mem_drop_take order _ _ k hlo hlt hk

theorem shiftClick_preserves_valid_anchor {α : Type} [DecidableEq α]
    (st : SelectionState α) (order : List α) (anc id : α)
    (hanc : st.anchor = some anc) (hmem : anc ∈ order) :
    (st.shiftClick order id).anchor = some anc ∧
      (st.shiftClick order id).primary = some id := by
  simp [SelectionState.shiftClick, SelectionState.effectiveAnchor, hanc, hmem]

theorem shiftClick_includes_both {α : Type} [DecidableEq α]
    (st : SelectionState α) (order : List α) (anc id : α)
    (hanc : st.anchor = some anc) (hmemA : anc ∈ order) (hmemId : id ∈ order) :
    anc ∈ (st.shiftClick order id).selected ∧ id ∈ (st.shiftClick order id).selected := by
  have hep := contiguousSlice_endpoints order anc id hmemA hmemId
  have hne : (contiguousSlice order anc id).isEmpty = false := by
    cases hcs : contiguousSlice order anc id with
    | nil => simp [hcs] at hep
    | cons _ _ => rfl
  simp [SelectionState.shiftClick, SelectionState.effectiveAnchor, hanc, hmemA, hne, hep]

/-! ## Right-click context rules, Cut dimming, Escape & Pruning -/

theorem contextClick_inside_preserves {α : Type} [DecidableEq α]
    (st : SelectionState α) (id : α) (hin : id ∈ st.selected) :
    (st.contextClick id).selected = st.selected := by
  simp [SelectionState.contextClick, hin]

theorem contextClick_outside_clears {α : Type} [DecidableEq α]
    (st : SelectionState α) (id : α) (hout : id ∉ st.selected) :
    (st.contextClick id).selected = [id] ∧
      (st.contextClick id).primary = some id ∧
      (st.contextClick id).anchor = some id := by
  simp [SelectionState.contextClick, hout]

theorem markCut_isCut_iff {α : Type} [DecidableEq α]
    (st : SelectionState α) (ids : List α) (x : α) :
    (st.markCut ids).isCut x = true ↔ x ∈ ids := by
  unfold SelectionState.markCut SelectionState.isCut
  simp only [Bool.not_false, Bool.true_and]
  exact decide_eq_true_iff

theorem markCopy_never_dims {α : Type} [DecidableEq α]
    (st : SelectionState α) (ids : List α) (x : α) :
    (st.markCopy ids).isCut x = false := by
  simp [SelectionState.markCopy, SelectionState.isCut]

theorem escapeReset_clears_and_collapses {α : Type} [DecidableEq α]
    (st : SelectionState α) :
    (st.escapeReset).cutIds = [] ∧
      (st.escapeReset).selected.length ≤ 1 ∧
      ∀ x, (st.escapeReset).isCut x = false := by
  unfold SelectionState.escapeReset SelectionState.isCut
  cases st.primary <;> simp

theorem pruneToVisible_sound {α : Type} [DecidableEq α]
    (st : SelectionState α) (valid : List α) (x : α) :
    x ∈ (st.pruneToVisible valid).selected ↔ (x ∈ st.selected ∧ x ∈ valid) := by
  simp [SelectionState.pruneToVisible]

/-! ## 2D Grid Navigation -/

theorem gridStep2D_zero (cols idx : Nat) (dx dy : Int) :
    gridStep2D cols 0 idx dx dy = 0 := by
  simp [gridStep2D]

theorem gridStep2D_in_bounds (cols total idx : Nat) (dx dy : Int) (ht : 0 < total) :
    gridStep2D cols total idx dx dy < total := by
  unfold gridStep2D
  dsimp only
  have hne : (total == 0) = false := beq_false_of_ne (Nat.ne_of_gt ht)
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let raw : Int := ((min idx (total - 1) : Nat) : Int) + dx + dy * ((max 1 cols : Nat) : Int)
  let cap : Int := ((total - 1 : Nat) : Int)
  change (max 0 (min raw cap)).toNat < total
  have hle1 : min raw cap ≤ cap := Int.min_le_right raw cap
  have hcap0 : (0 : Int) ≤ cap := Int.natCast_nonneg (total - 1)
  have hle2 : max (0 : Int) (min raw cap) ≤ cap := Int.max_le.mpr ⟨hcap0, hle1⟩
  have htoNat : (max (0 : Int) (min raw cap)).toNat ≤ total - 1 := by
    have := Int.toNat_le_toNat hle2
    simpa [cap] using this
  omega

end LeanUI.Kit.SelectionSpec
