import LeanUI.Headless
/-!
# Todo: list state, filters and text input

* `click:<10 + n>` toggles the n-th item, `click:1..3` switch the filter, `click:4` clears the
  finished items.
* A `text:<utf8>` event appends a new item, the way committed text from a text field would.
-/
namespace Examples.Todo

open LeanUI
open LeanUI.Kit.Theme
open LeanUI.Kit.Toolbar
open LeanUI.Kit.Icons
open LeanUI.Headless

structure Item where
  id : Nat
  title : String
  done : Bool := false

inductive Filter where
  | all | open_ | finished
  deriving DecidableEq

structure State where
  items : List Item := [
    { id := 0, title := "Read the Quick Start" },
    { id := 1, title := "Build the examples", done := true },
    { id := 2, title := "Render a screenshot headless" } ]
  nextId : Nat := 3
  filter : Filter := .all

def filterIds : List (Nat × Filter × String) :=
  [(1, .all, "all"), (2, .open_, "open"), (3, .finished, "done")]
def clearId : Nat := 4
/-- Row `n` is toggled by widget id `rowBase + n`. -/
def rowBase : Nat := 10

def update (s : State) : Event → State
  | .activate id =>
    if id == clearId then { s with items := s.items.filter (!·.done) }
    else if id ≥ rowBase then
      { s with items := s.items.map fun i => if i.id + rowBase == id then { i with done := !i.done } else i }
    else
      match filterIds.find? (·.1 == id) with
      | some (_, f, _) => { s with filter := f }
      | none => s
  | .text t =>
    if t.isEmpty then s
    else { s with items := s.items ++ [{ id := s.nextId, title := t }], nextId := s.nextId + 1 }
  | _ => s

def visible (s : State) : List Item :=
  match s.filter with
  | .all => s.items
  | .open_ => s.items.filter (!·.done)
  | .finished => s.items.filter (·.done)

def row (theme : Theme) (i : Item) : WidgetNode :=
  let pal := theme.palette
  let box :=
    WidgetNode.rrect
      (BoxStyle.row 0 |>.withAlign .center |>.withJustify .center |>.withFixedSize (pxToSub 18) (pxToSub 18))
      (if i.done then pal.accent else 0x00000000) (CornerRadii.uniform (pxToSub 5))
      (BorderStyle.uniform theme.borderWidth (if i.done then pal.accent else pal.border))
      (if i.done then [icon "check" pal.sendFg 12] else [])
  let color := if i.done then pal.textMuted else pal.textPrimary
  WidgetNode.focusable (rowBase + i.id) <|
    WidgetNode.rrect
      { BoxStyle.row (pxToSub 10) with
        align := .center, padding := Edges.xy (pxToSub 12) 0,
        minHeight := pxToSub 36, maxHeight := pxToSub 36 }
      pal.surface (CornerRadii.uniform (pxToSub 8)) (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
      [box, measuredLabel (pxToSub 18) [unshapedRun (uiText theme color) i.title]]
      (some (rowBase + i.id))

def view (theme : Theme) (s : State) : WidgetNode :=
  let pal := theme.palette
  let left := (s.items.filter (!·.done)).length
  let tabs := filterIds.map fun (id, _, label) => ({ widgetId := id, id := label, label } : SegmentedTab)
  let activeLabel := (filterIds.find? (·.2.1 == s.filter)).map (·.2.2) |>.getD "all"
  let titleStyle : TextStyle :=
    { uiText theme pal.textStrong 600 with sizeSub := pxToSub 17, lineHeightSub := pxToSub 22 }
  let header :=
    WidgetNode.box (BoxStyle.row (pxToSub 12) |>.withAlign .center)
      [ measuredLabel (pxToSub 22) [unshapedRun titleStyle "Todo"],
        buildMetricBadge theme s!"{left} left" "",
        buildSegmentedTabs theme tabs activeLabel ]
  let rows := (visible s).map (row theme)
  let footer :=
    WidgetNode.box (BoxStyle.row 0)
      [buildActionPill theme { widgetId := clearId, label := "Clear finished", icon := "trash", variant := .quiet }]
  WidgetNode.box
    (BoxStyle.col (pxToSub 10)
      |>.withAlign .stretch
      |>.withPadding (Edges.all (pxToSub 20))
      |>.withFixedSize (pxToSub 520) (pxToSub 330)
      |>.withBg pal.canvas)
    ([header] ++ rows ++ [footer])

def app : App State := { init := {}, update, view }

/-- Finish the third item, add one by text, then show only the open ones. -/
def demo : Demo :=
  Demo.ofApp "todo" "A todo list with filters, toggles and text input." app 520 330
    ["click:12", "text:Ship it", "click:2"]

end Examples.Todo
