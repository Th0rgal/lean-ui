/-!
# LeanUI.Kit.Selection — Verified Multi-Selection Reducer for 1D Trees & 2D Grids (`0` FFI)

Pure, polymorphic multi-selection state machine shared across `SidebarTree` (1D pre-order visible
tree rows) and `VirtualMasonryGrid` (row-major 2D photo/camera grids):
- **Plain click** (`plainClick`): selects `[id]`, sets `primary := some id` and `anchor := some id`.
- **Shift-click** (`shiftClick`): selects the exact contiguous inclusive range between `anchor`
  (falling back to `primary`, else `id`) and `id` in `order`, while preserving a valid `anchor`
  so consecutive Shift-clicks pivot cleanly around the original anchor.
- **Cmd/Ctrl-click** (`toggleClick`): toggles `id`'s membership in `selected` (symmetric difference).
- **Right-click** (`contextClick`): preserves an active multi-selection when right-clicking an item
  already inside `selected`; auto-clears outside selections to `[id]` when right-clicking an
  unselected item.
- **Cut / Copy dimming** (`markCut`, `markCopy`, `isCut`): tracks cut items for dimmed `0x70` rendering.
- **Escape reset** (`escapeReset`): clears active Cut/Copy state and collapses multi-selection back
  to `primary` (at most 1 item).
- **Visibility pruning** (`pruneToVisible`): drops deleted/filtered items while preserving valid ones.
- **2D Grid stepping** (`gridStep2D`): clamped row/column keyboard movement across 2D grids.

Formally verified in `LeanUI/Spec/SelectionSpec.lean`.
-/
namespace LeanUI.Kit

/-- Polymorphic multi-selection state over item identifiers `α` (`String` paths/SHAs or `Nat` IDs). -/
structure SelectionState (α : Type) where
  selected : List α := []
  primary : Option α := none
  anchor : Option α := none
  cutIds : List α := []
  clipboardIsCopy : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace SelectionState

variable {α : Type} [DecidableEq α]

/-- Number of currently selected items. -/
@[inline] def count (st : SelectionState α) : Nat :=
  st.selected.length

/-- Whether `id` is currently selected. -/
@[inline] def isSelected (st : SelectionState α) (id : α) : Bool :=
  decide (id ∈ st.selected)

/-- Whether `id` is marked as Cut (dimmed in UI; Copy does not dim). -/
@[inline] def isCut (st : SelectionState α) (id : α) : Bool :=
  !st.clipboardIsCopy && decide (id ∈ st.cutIds)

/-- Extract the contiguous inclusive slice of `order` between `a` and `b` (order-independent).
If either endpoint is absent from `order`, returns `[b]` when `b ∈ order`, else `[]`. -/
def contiguousSlice (order : List α) (a b : α) : List α :=
  let n := order.length
  let ia := order.idxOf a
  let ib := order.idxOf b
  if ia < n && ib < n then
    let lo := min ia ib
    let hi := max ia ib
    (order.drop lo).take (hi - lo + 1)
  else if ib < n then
    [b]
  else
    []

/-- Plain primary click: select `[id]` exclusively and establish `id` as both `primary` and `anchor`. -/
def plainClick (st : SelectionState α) (id : α) : SelectionState α :=
  { st with
    selected := [id]
    primary := some id
    anchor := some id }

/-- Resolve the effective anchor in `order` for a Shift-click on `id`. -/
def effectiveAnchor (st : SelectionState α) (order : List α) (id : α) : α :=
  match st.anchor with
  | some anc => if anc ∈ order then anc else
      match st.primary with
      | some p => if p ∈ order then p else id
      | none => id
  | none =>
      match st.primary with
      | some p => if p ∈ order then p else id
      | none => id

/-- Shift-click contiguous range selection across `order` (1D tree list or row-major 2D grid). -/
def shiftClick (st : SelectionState α) (order : List α) (id : α) : SelectionState α :=
  let anc := st.effectiveAnchor order id
  let range := contiguousSlice order anc id
  let nextSel := if range.isEmpty then [id] else range
  { st with
    selected := nextSel
    primary := some id
    anchor := some anc }

/-- Cmd/Ctrl-click toggle: remove `id` if already selected, otherwise append `id` and focus it. -/
def toggleClick (st : SelectionState α) (id : α) : SelectionState α :=
  if id ∈ st.selected then
    let rem := st.selected.filter (· != id)
    let nextPrim := if st.primary == some id then rem.getLast? else st.primary
    { st with
      selected := rem
      primary := nextPrim }
  else
    { st with
      selected := st.selected ++ [id]
      primary := some id
      anchor := some id }

/-- Unified pointer-click dispatch using LeanUI modifier bits (`Shift = 1`, `Ctrl = 2`, `Super/Cmd = 8`). -/
def handleClick (st : SelectionState α) (order : List α) (id : α) (mods : UInt32) : SelectionState α :=
  let isShift := (mods &&& 1) != 0
  let isToggle := (mods &&& 2) != 0 || (mods &&& 8) != 0
  if isShift then st.shiftClick order id
  else if isToggle then st.toggleClick id
  else st.plainClick id

/-- Secondary (right-click) context-menu selection rule:
- If `id` is already inside `st.selected`, preserve the entire multi-selection for bulk actions.
- If `id` is outside `st.selected`, auto-clear the previous selection and select `[id]`. -/
def contextClick (st : SelectionState α) (id : α) : SelectionState α :=
  if id ∈ st.selected then
    { st with primary := st.primary.orElse (fun _ => some id) }
  else
    { st with
      selected := [id]
      primary := some id
      anchor := some id }

/-- Stage `ids` (or the current selection when `ids` is empty) for a Cut operation (dims rows). -/
def markCut (st : SelectionState α) (ids : List α) : SelectionState α :=
  { st with
    cutIds := ids
    clipboardIsCopy := false }

/-- Stage `ids` for a Copy operation (enables Paste without dimming rows). -/
def markCopy (st : SelectionState α) (ids : List α) : SelectionState α :=
  { st with
    cutIds := ids
    clipboardIsCopy := true }

/-- Escape key reset: clear Cut/Copy clipboard staging and collapse multi-selection to `primary` (`≤ 1`). -/
def escapeReset (st : SelectionState α) : SelectionState α :=
  let kept := match st.primary with
    | some p => [p]
    | none => []
  { st with
    selected := kept
    anchor := st.primary
    cutIds := []
    clipboardIsCopy := false }

/-- Prune `selected`, `cutIds`, `primary`, and `anchor` against the currently visible/existing `valid` items. -/
def pruneToVisible (st : SelectionState α) (valid : List α) : SelectionState α :=
  let nextSel := st.selected.filter (· ∈ valid)
  let nextCut := st.cutIds.filter (· ∈ valid)
  let nextPrim := match st.primary with
    | some p => if p ∈ valid then some p else nextSel.head?
    | none => nextSel.head?
  let nextAnc := match st.anchor with
    | some a => if a ∈ valid then some a else nextPrim
    | none => nextPrim
  { st with
    selected := nextSel
    primary := nextPrim
    anchor := nextAnc
    cutIds := nextCut }

end SelectionState

/-- Clamped 2D grid index movement (`dx` columns, `dy` rows in a grid of `cols` columns and `total` items).
Returns `0` when `total = 0`, otherwise an index strictly `< total`. -/
def gridStep2D (cols total idx : Nat) (dx dy : Int) : Nat :=
  if total == 0 then 0
  else
    let c := max 1 cols
    let clamped := min idx (total - 1)
    let raw : Int := (clamped : Int) + dx + dy * (c : Int)
    let bounded : Int := max 0 (min raw ((total - 1 : Nat) : Int))
    bounded.toNat

end LeanUI.Kit
