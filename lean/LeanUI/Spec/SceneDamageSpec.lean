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
