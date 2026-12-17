import LeanUI.Runtime
/-!
# RuntimeLifecycleSpec — Native IME Cursor Rectangles, Focus-Loss Hygiene & Scale Hot-Switch

## Human Spec Card
- **Target**: `subRectToImeLogical`, `resolveImeCaretRect`, `retainOnFocus`, `RuntimeState.stepEvent`
- **Guarantees**:
  1. `subRectToImeLogical` maps any `SubPx` (`1/64` logical px) input hit-region to a non-empty
     surface-local logical-pixel rectangle (`w >= 1`, `h >= 1`, `isEmpty = false`) containing its
     logical origin `(r.x / 64, r.y / 64)`.
  2. `resolveImeCaretRect` returns `external` for external web fields (`externalOwner`) and falls
     back to the focused native `LeanUI` text input's logical rectangle from `hitRegions`.
  3. `retainOnFocus false` clears both `pressedEntity` and `activeScrollbarDrag` to `none` so a
     focus steal mid-press never triggers a ghost activation on return.
  4. `stepEvent` applies the DPI scale and clears active scrollbar drag geometry (`.scale`).
- **Two-Sided Mutant Witnesses**:
  - `mutantExternalOnlyImeCaret`: reproduces the pre-Wave-4 `Runtime.lean:1006` bug that returned
    `none` for every native `Composer` / `CommandPalette` / `InlineRename` field.
  - `mutant_w4_2_ghost_activation_after_focus_loss`: models the pre-Wave-4 focus transition that retained
    `pressedEntity` across `.windowFocus false`.
  - `mutant_w4_3_stale_scrollbar_drag_on_scale_switch`: models the pre-Wave-4 scale transition that retained
    `activeScrollbarDrag` across `.scale`.
-/
namespace LeanUI.Spec

open LeanUI

/-- Surface-local IME rectangles are never empty and always contain their top-left logical pixel. -/
theorem subRectToImeLogical_nonempty_and_contains_origin (r : Rect) :
    let lr := subRectToImeLogical r
    1 ≤ lr.w ∧ 1 ≤ lr.h ∧ lr.isEmpty = false ∧ lr.contains lr.x lr.y = true := by
  have hw : 1 ≤ (subRectToImeLogical r).w := by
    dsimp [subRectToImeLogical, subPerPx]; omega
  have hh : 1 ≤ (subRectToImeLogical r).h := by
    dsimp [subRectToImeLogical, subPerPx]; omega
  refine ⟨hw, hh, ?_, ?_⟩
  · unfold Rect.isEmpty
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  · unfold Rect.contains Rect.right Rect.bottom
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- Exact logical coordinates for pixel-aligned `SubPx` hit regions (`64 * x`, `64 * y`). -/
theorem subRectToImeLogical_exact_on_aligned (x y : Int) (w h : Nat)
    (hw : 1 ≤ w) (hh : 1 ≤ h) :
    subRectToImeLogical ⟨x * 64, y * 64, (w : Int) * 64, (h : Int) * 64⟩ =
      ⟨x, y, (w : Int), (h : Int)⟩ := by
  dsimp [subRectToImeLogical, subPerPx]
  congr 1 <;> omega

/-- External text fields (`externalOwner`) forward their own logical caret rectangle verbatim. -/
theorem resolveImeCaretRect_external (extOwner : EntityId) (ext : Option Rect)
    (regions : List (EntityId × Rect)) :
    resolveImeCaretRect extOwner (some extOwner) ext regions = ext := by
  simp [resolveImeCaretRect]

/-- Focused native `LeanUI` text inputs resolve a non-`none` logical IME rectangle from `hitRegions`. -/
theorem resolveImeCaretRect_native_hit (extOwner nativeId : EntityId) (sr : Rect)
    (ext : Option Rect) (hne : nativeId ≠ extOwner) :
    resolveImeCaretRect extOwner (some nativeId) ext [(nativeId, sr)] =
      some (subRectToImeLogical sr) := by
  have hbeq : (some nativeId == some extOwner) = false := by
    cases h : (some nativeId == some extOwner)
    · rfl
    · have heq : some nativeId = some extOwner := eq_of_beq h
      injection heq with h1
      exact False.elim (hne h1)
  simp [resolveImeCaretRect, hbeq]

/-- Unfocused windows (`textOwner = none`) never report an IME cursor rectangle. -/
theorem resolveImeCaretRect_unfocused (extOwner : EntityId) (ext : Option Rect)
    (regions : List (EntityId × Rect)) :
    resolveImeCaretRect extOwner none ext regions = none := by
  simp [resolveImeCaretRect]

/-- Losing window focus clears transient press and drag state; retaining focus preserves it. -/
theorem retainOnFocus_contract {α : Type} (cur : Option α) :
    retainOnFocus false cur = none ∧ retainOnFocus true cur = cur := by
  simp [retainOnFocus]

/-- Changing DPI scale always invalidates active scrollbar drag geometry. -/
theorem scale_clears_drag {σ : Type} (rt : Runtime.RuntimeState σ)
    (onEvent : σ → Event → σ × Damage) (scale : Nat) :
    let next := rt.stepEvent onEvent (.scale scale)
    next.activeScrollbarDrag = none ∧ next.wayland.scale120 = (if scale > 0 then scale else 120) := by
  simp [Runtime.RuntimeState.stepEvent, Runtime.RuntimeState.stepEvent.stepEventNormal,
    Runtime.RuntimeState.effectiveTextOwner, Runtime.RuntimeState.modalKitTextOwner,
    Runtime.RuntimeState.isFocusPresent]

/-! ## Negative Mutant Witnesses (Refuting Pre-Wave-4 `Runtime.lean` Bugs) -/

/-- Mutant W4-1 (`Runtime.lean:1006` before Wave 4): ignores native `hitRegions` text fields. -/
def mutantExternalOnlyImeCaret (externalOwner : EntityId) (textOwner : Option EntityId)
    (external : Option Rect) : Option Rect :=
  if textOwner == some externalOwner then external else none

theorem mutant_w4_1_strands_native_composer_ime :
    let extOwner : EntityId := 0xFFFFFFFF
    let composerId : EntityId := 5001
    let regions := [(composerId, ⟨240 * 64, 720 * 64, 600 * 64, 42 * 64⟩)]
    mutantExternalOnlyImeCaret extOwner (some composerId) none = none ∧
    resolveImeCaretRect extOwner (some composerId) none regions =
      some ⟨240, 720, 600, 42⟩ := by
  decide

theorem mutant_w4_2_ghost_activation_after_focus_loss :
    let rt : Runtime.RuntimeState Unit := {
      app := (), wayland := {}, windowFocused := true
      pressedEntity := some 42, hitRegions := [(42, ⟨0, 0, 64, 64⟩)] }
    let onEvent : Unit → Event → Unit × Damage := fun _ _ => ((), none)
    let release := Event.pointerButton 0 0 0x110 false
    let stale := ({ rt with windowFocused := false }).stepEvent onEvent (.windowFocus true)
    let clean := (rt.stepEvent onEvent (.windowFocus false)).stepEvent onEvent (.windowFocus true)
    stale.effectiveEvent release = .activate 42 ∧ clean.effectiveEvent release = release := by
  exact ⟨rfl, rfl⟩

theorem mutant_w4_3_stale_scrollbar_drag_on_scale_switch :
    let drag : Runtime.ScrollbarDragState := {
      regionId := 7, grabOffsetSub := 0, lastPy := 0
      geom := (scrollbarGeometry ⟨0, 0, 6400, 6400⟩ 6400 0).getD default }
    let rt : Runtime.RuntimeState Unit := {
      app := (), wayland := { scale120 := 192 }
      activeScrollbarDrag := some drag }
    let stale := { rt with wayland := { rt.wayland with scale120 := 240 } }
    let clean := rt.stepEvent (fun _ _ => ((), none)) (.scale 240)
    stale.activeScrollbarDrag = some drag ∧ clean.activeScrollbarDrag = none := by
  exact ⟨rfl, rfl⟩

end LeanUI.Spec
