import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.V2Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
/-!
# LeanUI.Widgets.SidebarTree — Expandable Sidebar Tree (`0` FFI)

Pure sidebar tree built on `LeanUI.V2.SidebarTree`, `ExpandState`, `toggleExpand`,
and `visibleTreeRows`. Flatten is a depth-annotated pre-order DFS; rows paint a
chevron, an optional status dot, a tabular badge, and quiet `1px` `--focus-border`
(`quietFocusChrome.borderWidth`, `0` outer halo) on the focused row.
-/
namespace LeanUI.Widgets

open LeanUI.V2 (SidebarTree ExpandState toggleExpand visibleTreeRows quietFocusChrome)

/-- Display metadata for one sidebar node, keyed by the `EntityId` stored in the tree. -/
structure SidebarNodeInfo where
  id : WidgetId
  label : String
  badgeCount : Option Nat := none
  statusColor : Option Color := none
  isFolder : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Sidebar tree view: forest, expansion, selection, and row metrics. -/
structure SidebarTreeSpec where
  roots : List LeanUI.V2.SidebarTree := []
  expandedIds : List EntityId := []
  selectedId : Option WidgetId := none
  focusedId : Option WidgetId := none
  indentPerDepthSub : SubPx := pxToSub 14
  rowHeightSub : SubPx := pxToSub 28
  deriving Repr, Inhabited

/-- `ExpandState` that is true exactly on `expandedIds`. -/
def expandStateOf (expandedIds : List EntityId) : ExpandState :=
  fun id => id ∈ expandedIds

/-- Toggle one node's expansion, returning the updated id list. -/
def toggleSidebarNode (expandedIds : List EntityId) (id : EntityId) : List EntityId :=
  let s := toggleExpand id (expandStateOf expandedIds)
  if s id then id :: expandedIds.filter (· != id) else expandedIds.filter (· != id)

/-- One visible row: tree id, depth, and whether that node is expanded. -/
structure SidebarFlatRow where
  id : EntityId
  depth : Nat
  expanded : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Depth-annotated pre-order DFS. The id sequence of one tree matches `visibleTreeRows`. -/
def flattenVisibleSidebar (s : ExpandState) (depth : Nat := 0) :
    LeanUI.V2.SidebarTree → List SidebarFlatRow
  | .node id kids =>
    let expanded := s id
    { id := id, depth := depth, expanded := expanded } ::
      if expanded then kids.flatMap (flattenVisibleSidebar s (depth + 1)) else []

/-- Move selection one step through the visible rows (`delta` `1` down, `-1` up). -/
def stepSidebarSelection (rows : List EntityId) (selected : Option EntityId) (delta : Int) :
    Option EntityId :=
  match rows with
  | [] => none
  | r :: rs =>
    let ids := r :: rs
    let idx := match selected with
      | none => 0
      | some id => ids.idxOf id
    let n := ids.length
    let next := max 0 (min (n - 1) ((idx : Int) + delta).toNat)
    ids[next]?

/-- Right-pointing chevron (collapsed) in the 16px view box, tenths of a pixel. -/
def sidebarChevronRightPaths : List (List (Int × Int)) := [[(60, 40), (100, 80), (60, 120)]]

/-- Down-pointing chevron (expanded). -/
def sidebarChevronDownPaths : List (List (Int × Int)) := [[(40, 60), (80, 100), (120, 60)]]

/-- Deterministic `InlineRun` for a sidebar label or tabular badge. -/
def sidebarSynthRun (style : TextStyle) (text : String) : InlineRun :=
  let charAdv : SubPx := max (6 * subPerPx) (style.sizeSub / 2)
  let glyphs : List ShapedGlyph :=
    text.toList.mapIdx fun idx c => {
      glyphId := c.toNat
      cluster := idx
      xAdvance := charAdv
      isBreakOpportunity := c == ' '
      isHardBreak := false
    }
  { glyphs := glyphs, style := style, allowBreakAfter := false, hardBreakAfter := false,
    isSynthetic := true }

/-- Lookup display info for a tree id. -/
def sidebarInfoOf (infos : List SidebarNodeInfo) (id : EntityId) : SidebarNodeInfo :=
  (infos.find? (·.id == id)).getD { id := id, label := toString id }

/-- One sidebar row: indent, chevron, status dot, label, tabular badge, quiet focus border. -/
def buildSidebarRow (theme : Theme) (availW : SubPx) (spec : SidebarTreeSpec)
    (info : SidebarNodeInfo) (row : SidebarFlatRow) : WidgetNode :=
  let pal := theme.palette
  let selected := spec.selectedId == some info.id
  let focused := spec.focusedId == some info.id
  let quietW : SubPx := pxToSub quietFocusChrome.borderWidth
  let indent := row.depth * spec.indentPerDepthSub
  let labelColor := if selected then pal.textStrong else pal.textPrimary
  let labelStyle : TextStyle := { (Theme.bodyText theme) with color := labelColor }
  let badgeStyle : TextStyle :=
    { (Theme.codeText theme) with sizeSub := theme.typo.xs, color := pal.textMuted }
  let chevron : WidgetNode :=
    if info.isFolder || row.expanded then
      .mk none false false (BoxStyle.row 0 |>.withFixedSize (pxToSub 12) (pxToSub 12))
        (.vectorIcon (if row.expanded then sidebarChevronDownPaths else sidebarChevronRightPaths)
          pal.textMuted)
        []
    else
      WidgetNode.box (BoxStyle.row 0 |>.withFixedSize (pxToSub 12) (pxToSub 12)) []
  let status : List WidgetNode :=
    match info.statusColor with
    | none => []
    | some c =>
      [WidgetNode.rrect
        (BoxStyle.row 0 |>.withFixedSize (pxToSub 6) (pxToSub 6))
        c (CornerRadii.uniform (pxToSub 3))]
  let badge : List WidgetNode :=
    match info.badgeCount with
    | none => []
    | some n =>
      let badgeText := toString n
      let badgeW : SubPx := pxToSub (max 16 (badgeText.length * 8 + 8))
      [WidgetNode.rrect
        (BoxStyle.row 0
          |>.withAlign .center |>.withJustify .center
          |>.withFixedSize badgeW (pxToSub 16))
        pal.surface
        (CornerRadii.uniform theme.radiusSm)
        (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
        [WidgetNode.text
          (BoxStyle.row 0 |>.withFixedSize (badgeW - pxToSub 4) (pxToSub 14))
          theme.typo.lineTight
          [sidebarSynthRun badgeStyle badgeText]]]
  let labelW : SubPx :=
    availW - indent - pxToSub 12 - pxToSub 8 - pxToSub 48
  let rowNode : WidgetNode :=
    WidgetNode.box
      (BoxStyle.row (pxToSub 6)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 8 + 0) 0)
        |>.withFixedSize availW spec.rowHeightSub
        |>.withBg (if selected then pal.rowActive else 0)
        |>.withBorder (if focused then quietW else 0)
          (if focused then pal.focusRing else 0))
      ([ WidgetNode.box (BoxStyle.row 0 |>.withFixedSize indent spec.rowHeightSub) []
       , chevron ] ++ status ++
       [ WidgetNode.text
           (BoxStyle.row 0 |>.withFixedSize (max (pxToSub 8) labelW) (pxToSub 18))
           theme.typo.lineBase
           [sidebarSynthRun labelStyle info.label] ] ++ badge)
  WidgetNode.focusable info.id rowNode

/-- Build the sidebar: visible rows of every root, in order, under `expandStateOf`. -/
def buildSidebarTreeWidget (theme : Theme) (availW : SubPx) (spec : SidebarTreeSpec)
    (infos : List SidebarNodeInfo := []) : WidgetNode :=
  let s := expandStateOf spec.expandedIds
  let rows := spec.roots.flatMap (flattenVisibleSidebar s)
  let children := rows.map fun row =>
    buildSidebarRow theme availW spec (sidebarInfoOf infos row.id) row
  let h := max spec.rowHeightSub (children.length * spec.rowHeightSub)
  WidgetNode.box
    (BoxStyle.col 0 |>.withFixedSize availW h |>.withBg theme.palette.sidebar)
    children

end LeanUI.Widgets
