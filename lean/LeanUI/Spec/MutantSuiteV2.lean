import LeanUI.V2Defs
import LeanUI.Widgets.Composer
import LeanUI.Kit.Selection
/-!
# MutantSuiteV2 — two-sided negative witnesses for the v2 contracts

Each mutant is a plausible wrong implementation. The theorem shows a concrete
input on which the mutant breaks a contract the reference satisfies.
-/
namespace LeanUI.V2.Mutant

open LeanUI
open LeanUI.V2
open LeanUI.Widgets (ComposerBuffer)

/-- Mutant: prepend content but leave `offsetY` where it was, so the anchor jumps. -/
def reanchorPrependFrozen (s : ScrollAnchor) (delta : Nat) : ScrollAnchor :=
  { s with scrollLimit := s.scrollLimit + (delta : Int) }

def sampleAnchor : ScrollAnchor :=
  { index := 3, anchorViewportY := 40, offsetY := 80, scrollLimit := 200, pinnedToBottom := false }

theorem reanchorPrependFrozen_jumps_negWitness :
    (reanchorScrollOnPrepend sampleAnchor 24).offsetY = sampleAnchor.offsetY + 24 ∧
      (reanchorPrependFrozen sampleAnchor 24).offsetY = sampleAnchor.offsetY ∧
      (reanchorPrependFrozen sampleAnchor 24).offsetY ≠
        (reanchorScrollOnPrepend sampleAnchor 24).offsetY := by
  decide

/-- Mutant: bucket-modulo hash. Keys `1` and `3` share a bucket, so a lookup of `3`
returns the value stored for `1`. -/
def mod2Hash (n : Nat) : UInt64 := (n % 2).toUInt64

theorem mod2Hash_collision_negWitness :
    let c := (LruCache.mk [] 4).insert mod2Hash (1 : Nat) (10 : Nat)
    ¬ CollisionFreeOn mod2Hash [1, 3] ∧ c.lookup mod2Hash (3 : Nat) = some 10 := by
  refine ⟨?_, by decide⟩
  intro h
  have := h 1 (by simp) 3 (by simp) rfl
  simp at this

/-- Reference lookup under a collision-free trace returns the stored value. -/
def idHash (n : Nat) : UInt64 := n.toUInt64

theorem idHash_lookup_keeps :
    let c := ((LruCache.mk [] 4).insert idHash (1 : Nat) (10 : Nat)).insert idHash 2 20
    CollisionFreeOn idHash [1, 2] ∧ c.lookup idHash 1 = some 10 ∧ c.lookup idHash 2 = some 20 := by
  refine ⟨?_, by decide, by decide⟩
  intro a ha b hb hab
  have : a.toUInt64 = b.toUInt64 := by simpa [idHash] using hab
  have ha' : a = 1 ∨ a = 2 := by simpa using ha
  have hb' : b = 1 ∨ b = 2 := by simpa using hb
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> first | rfl | cases this

/-- Mutant: a focus request that ignores the modal trap. -/
def requestNoTrap (s : FocusState) (id : EntityId) : FocusState :=
  { s with owner := some id }

theorem requestNoTrap_escapes_negWitness :
    let s : FocusState := { owner := some 1, traps := [[1, 2]] }
    (s.request 7).owner = some 1 ∧ (requestNoTrap s 7).owner = some 7 ∧
      FocusState.admits s 7 = false := by
  unfold requestNoTrap FocusState.request FocusState.admits
  decide

/-- Mutant: focus chrome that paints a 4px outer halo. -/
def haloChrome : FocusChrome := { borderWidth := 1, outerHaloWidth := 4 }

theorem haloChrome_negWitness :
    focusOuterHaloWidth quietFocusChrome = 0 ∧ focusOuterHaloWidth haloChrome = 4 ∧
      focusOuterHaloWidth haloChrome ≠ focusOuterHaloWidth quietFocusChrome := by
  decide

/-- Mutant: IME commit that parks the caret past the text. -/
def applyImeUnclamped (buf : ComposerBuffer) (commit : String) : ComposerBuffer :=
  let next := buf.applyImeBatch 0 0 commit ""
  { next with cursorOffset := next.text.length + commit.length }

theorem applyImeUnclamped_negWitness :
    let buf : ComposerBuffer := { text := "ab", cursorOffset := 1 }
    let good := buf.applyImeBatch 0 0 "X" ""
    let bad := applyImeUnclamped buf "X"
    good.cursorOffset ≤ good.text.length ∧ good.imePreeditText = "" ∧
      bad.text.length < bad.cursorOffset ∧ bad.imePreeditText = "" := by
  decide

theorem undo_single_keeps :
    let buf : ComposerBuffer := { text := "ab", cursorOffset := 1 }
    let edited := buf.applyImeBatch 0 0 "Z" ""
    edited.undo.text = "ab" ∧ edited.undo.cursorOffset = 1 ∧ edited.undo.imePreeditText = "" := by
  decide

/-- Mutant: right-click always clears multi-selection even when clicking inside the active selection,
breaking bulk context actions (Favorite, Move, Trash). -/
def contextClickAlwaysClear (st : LeanUI.Kit.SelectionState Nat) (id : Nat) :
    LeanUI.Kit.SelectionState Nat :=
  st.plainClick id

theorem contextClickAlwaysClear_drops_multi_negWitness :
    let st : LeanUI.Kit.SelectionState Nat :=
      (({} : LeanUI.Kit.SelectionState Nat).plainClick 10).shiftClick [10, 20, 30] 30
    (st.contextClick 20).selected = [10, 20, 30] ∧
      (contextClickAlwaysClear st 20).selected = [20] ∧
      (contextClickAlwaysClear st 20).selected ≠ (st.contextClick 20).selected := by
  decide

/-- Mutant: Shift-click overwrites `anchor` with the newly clicked `id`, so a second Shift-click
loses the original pivot row. -/
def shiftClickOverwriteAnchor (st : LeanUI.Kit.SelectionState Nat) (order : List Nat) (id : Nat) :
    LeanUI.Kit.SelectionState Nat :=
  { (st.shiftClick order id) with anchor := some id }

theorem shiftClickOverwriteAnchor_loses_pivot_negWitness :
    let order := [1, 2, 3, 4]
    let s0 := ({} : LeanUI.Kit.SelectionState Nat).plainClick 2
    let good := (s0.shiftClick order 4).shiftClick order 1
    let bad := (shiftClickOverwriteAnchor s0 order 4).shiftClick order 1
    good.selected = [1, 2] ∧ bad.selected = [1, 2, 3, 4] ∧ good.selected ≠ bad.selected := by
  decide

end LeanUI.V2.Mutant
