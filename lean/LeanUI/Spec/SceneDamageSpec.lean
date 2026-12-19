import LeanUI.Scene
/-!
# SceneDamageSpec — U7 stable-node invalidation
-/
namespace LeanUI.Spec

open LeanUI

private def oldBox : Rect := { x := 10, y := 20, w := 40, h := 30 }
private def newBox : Rect := { x := 50, y := 20, w := 40, h := 30 }
private def rec (r : Rect) (fp : UInt64) : SceneNodeRecord :=
  { id := 7, effectBoundsDev := r, fingerprint := fp }

/-- Identical records are quiescent. -/
theorem identical_records_quiescent : diffSceneNodes #[rec oldBox 1] #[rec oldBox 1] = {} := by
  decide

/-- Moving a node damages both its old and new paint bounds. -/
theorem moved_node_damages_old_and_new :
    let d := (diffSceneNodes #[rec oldBox 1] #[rec newBox 2]).damage
    d.covers 10 20 = true ∧ d.covers 50 20 = true := by
  decide

/-- Removal and insertion remain visible changes. -/
theorem removal_and_insertion_change :
    (diffSceneNodes #[rec oldBox 1] #[]).changed = [7] ∧
    (diffSceneNodes #[] #[rec newBox 2]).changed = [7] := by
  decide

end LeanUI.Spec

namespace LeanUI.Spec.SceneDamage

/-- A local draw can transform the accumulated color at the sample. The environment
    (including resolved clips, texture contents and blending) is fixed across frames. -/
abbrev Shade := Prim → Int → Int → Color → Color

def hits (x y : Int) (p : Prim) : Bool :=
  p.bounds.any fun r => r.contains x y

def pixel (shade : Shade) (x y : Int) (clear : Color) (draws : List Prim) : Color :=
  draws.foldl (fun c p => if hits x y p then shade p x y c else c) clear

/-- Replay starts from clear, with disjoint draws culled. Outside the damage,
    read the previous device target. -/
def replay (shade : Shade) (clear : Color) (prior : Int → Int → Color)
    (next : List Prim) (dirty : Rect) (x y : Int) : Color :=
  if dirty.contains x y then
    pixel shade x y clear (next.filter fun p => p.intersects dirty) else prior x y

def Covered (dirty : Rect) (edits : List Prim) : Prop :=
  ∀ p ∈ edits, ∀ x y, hits x y p = true → dirty.contains x y = true

private theorem localOnly (shade : Shade) (x y : Int) (draws : List Prim)
    (keep : Prim → Bool) (h : ∀ p ∈ draws, hits x y p = true → keep p = true)
    (clear : Color) :
    pixel shade x y clear (draws.filter keep) = pixel shade x y clear draws := by
  induction draws generalizing clear with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun q hq => h q (by simp [hq]))
    cases hk : keep p with
    | true => simp [pixel, hk] at tail ⊢; apply tail
    | false =>
      have miss : hits x y p = false := by
        cases e : hits x y p with
        | false => rfl
        | true => exact absurd (h p (by simp) e) (by simp [hk])
      simpa [pixel, hk, miss, List.filter_cons] using tail clear

/-- The order on either side of the edit is significant, even with identical bounds. -/
theorem replay_eq_full (shade : Shade) (clear : Color) (before removed added after : List Prim)
    (dirty : Rect) (oldCover : Covered dirty removed) (newCover : Covered dirty added)
    (x y : Int) :
    replay shade clear (fun i j => pixel shade i j clear (before ++ removed ++ after))
      (before ++ added ++ after) dirty x y =
      pixel shade x y clear (before ++ added ++ after) := by
  unfold replay
  split
  next inside =>
    apply localOnly
    intro p _ hp
    unfold hits at hp
    unfold Prim.intersects
    cases e : p.bounds with
    | none => rfl
    | some r =>
      simp [e, Rect.contains] at hp inside ⊢
      omega
  next outside =>
    have erase (edits : List Prim) (cov : Covered dirty edits) :
        pixel shade x y clear (before ++ edits ++ after) =
        pixel shade x y clear (before ++ after) := by
      have empty := localOnly shade x y edits (fun _ => false)
        (fun p h hp => False.elim (outside (cov p h x y hp))) (pixel shade x y clear before)
      have nil : edits.filter (fun _ => false) = [] := by simp [List.filter_eq_nil_iff]
      simp [pixel, nil] at empty
      simp only [pixel, List.foldl_append]
      rw [← empty]
    exact (erase removed oldCover).trans (erase added newCover).symm

private def ink : Shade
  | .quad _ c _ _ _, _, _, _ => c
  | _, _, _, c => c

private def dot (c : Color) : Prim := .quad ⟨1, 0, 1, 1⟩ c 0 0 0
private def priorInk (x y : Int) := pixel ink x y 0 [dot 1, dot 2]

theorem reorder_repaint :
    replay ink 0 priorInk [dot 2, dot 1] ⟨1, 0, 1, 1⟩ 1 0 = 1 ∧
    replay ink 0 priorInk [] ⟨1, 0, 1, 1⟩ 1 0 = 0 := by decide

/-- A bounds-only or unordered diff misses this change. -/
theorem missed_reorder_mutant :
    replay ink 0 priorInk [dot 2, dot 1] ⟨0, 0, 1, 1⟩ 1 0 ≠
    pixel ink 1 0 0 [dot 2, dot 1] := by decide

theorem stale_target_mutant :
    replay ink 0 (fun _ _ => 1) [dot 1, dot 2] ⟨0, 0, 1, 1⟩ 1 0 ≠ priorInk 1 0 := by decide

end LeanUI.Spec.SceneDamage
