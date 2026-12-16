import LeanUI.Headless
/-!
# Dashboard: cards, a bar chart and a table from plain boxes

Nothing here is a special widget: the chart is a row of `rrect`s whose heights come from the data,
the table is rows of labels. The three range tabs (`click:1..3`) swap the data set.
-/
namespace Examples.Dashboard

open LeanUI
open LeanUI.Kit.Theme
open LeanUI.Kit.Toolbar
open LeanUI.Headless

structure Range where
  label : String
  revenue : String
  orders : String
  conversion : String
  deltas : List (String × Bool)
  bars : List Nat
  deriving Inhabited

structure State where
  range : Nat := 0

def ranges : Array Range := #[
  { label := "7d", revenue := "$12,480", orders := "318", conversion := "3.4%",
    deltas := [("+8.2%", true), ("+3.1%", true), ("−0.4%", false)],
    bars := [42, 55, 38, 71, 64, 80, 58] },
  { label := "30d", revenue := "$51,903", orders := "1,274", conversion := "3.1%",
    deltas := [("+12.7%", true), ("+9.8%", true), ("−1.2%", false)],
    bars := [48, 52, 60, 45, 70, 66, 74] },
  { label := "90d", revenue := "$148,220", orders := "3,905", conversion := "2.9%",
    deltas := [("+4.0%", true), ("−2.3%", false), ("−0.9%", false)],
    bars := [60, 58, 63, 55, 61, 69, 72] } ]

def update (s : State) : Event → State
  | .activate id => if id ≥ 1 && id ≤ ranges.size then { s with range := id - 1 } else s
  | _ => s

private def card (theme : Theme) (title value : String) (delta : String × Bool) : WidgetNode :=
  let pal := theme.palette
  let tone := if delta.2 then pal.success else pal.danger
  WidgetNode.rrect
    { BoxStyle.col (pxToSub 6) with
      padding := Edges.all (pxToSub 14), grow := 1, basis := 0 }
    pal.surface (CornerRadii.uniform (pxToSub 10)) (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
    [ measuredLabel (pxToSub 16) [unshapedRun (captionText theme pal.textMuted) title],
      measuredLabel (pxToSub 32) [unshapedRun (tabularMonoText theme 24 32 pal.textStrong) value],
      buildMetricBadge theme delta.1 "" (some tone) ]

private def chart (theme : Theme) (bars : List Nat) : WidgetNode :=
  let pal := theme.palette
  let columns := bars.map fun v =>
    WidgetNode.rrect (BoxStyle.col 0 |>.withFixedSize (pxToSub 34) (pxToSub (v * 12 / 10)))
      pal.accent (CornerRadii.uniform (pxToSub 4)) {} []
  WidgetNode.rrect
    { BoxStyle.row (pxToSub 14) with
      align := .end_, justify := .spaceBetween, padding := Edges.all (pxToSub 14), grow := 1, basis := 0 }
    pal.surface (CornerRadii.uniform (pxToSub 10)) (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
    columns

/-- Column widths in px, shared by the header and the body rows so the columns line up. -/
private def columnWidths : List Nat := [300, 120, 120]

private def tableRow (theme : Theme) (cells : List String) (strong : Bool := false) : WidgetNode :=
  let pal := theme.palette
  let style := if strong then captionText theme pal.textMuted 500 else uiText theme pal.textPrimary
  WidgetNode.box
    { BoxStyle.row 0 with align := .center, minHeight := pxToSub 28, maxHeight := pxToSub 28 }
    ((cells.zip columnWidths).map fun (c, w) =>
      WidgetNode.box
        (BoxStyle.row 0 |>.withFixedSize (pxToSub w) (pxToSub 20))
        [measuredLabel (pxToSub 18) [unshapedRun style c]])

def view (theme : Theme) (s : State) : WidgetNode :=
  let pal := theme.palette
  let r := ranges[s.range]!
  let tabs := (ranges.toList.zipIdx).map fun (rg, i) =>
    ({ widgetId := i + 1, id := rg.label, label := rg.label } : SegmentedTab)
  let titleStyle : TextStyle :=
    { uiText theme pal.textStrong 600 with sizeSub := pxToSub 17, lineHeightSub := pxToSub 22 }
  let header :=
    WidgetNode.box (BoxStyle.row (pxToSub 12) |>.withAlign .center)
      [ measuredLabel (pxToSub 22) [unshapedRun titleStyle "Sales"],
        buildSegmentedTabs theme tabs r.label ]
  let d0 := r.deltas.getD 0 ("", true)
  let d1 := r.deltas.getD 1 ("", true)
  let d2 := r.deltas.getD 2 ("", true)
  let cards :=
    WidgetNode.box { BoxStyle.row (pxToSub 12) with align := .stretch }
      [card theme "Revenue" r.revenue d0, card theme "Orders" r.orders d1, card theme "Conversion" r.conversion d2]
  let table :=
    WidgetNode.rrect
      { BoxStyle.col 0 with align := .stretch, padding := Edges.xy (pxToSub 14) (pxToSub 6) }
      pal.surface (CornerRadii.uniform (pxToSub 10)) (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
      [ tableRow theme ["Product", "Units", "Revenue"] true,
        tableRow theme ["Aperture Lens", "112", "$5,320"],
        tableRow theme ["Field Notebook", "96", "$2,016"],
        tableRow theme ["Travel Tripod", "54", "$3,240"] ]
  WidgetNode.box
    (BoxStyle.col (pxToSub 12)
      |>.withAlign .stretch
      |>.withPadding (Edges.all (pxToSub 20))
      |>.withFixedSize (pxToSub 720) (pxToSub 520)
      |>.withBg pal.canvas)
    [header, cards, WidgetNode.box { BoxStyle.row 0 with align := .stretch, minHeight := pxToSub 140, maxHeight := pxToSub 140 } [chart theme r.bars], table]

def app : App State := { init := {}, update, view }

/-- Switch from the 7 day to the 90 day range. -/
def demo : Demo :=
  Demo.ofApp "dashboard" "KPI cards, a bar chart and a table; the tabs switch the date range." app 720 520
    ["click:3"]

end Examples.Dashboard
