import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Kit.Theme
import LeanUI.Kit.Icons
/-!
# LeanUI.Kit.Toolbar — Aligned `35px` Stage Header, Segmented Filter Tabs & HarfBuzz-Centered Pills (`0` FFI)

Canonical header/toolbar components shared across Folio Photos, Fuji Bridge, Scribe, and Murmure:
- `35px` optical baseline aligned with `SidebarTree`'s `35px` topbar (`1px` bottom `pal.borderSubtle`).
- Intrinsically sized pills and action buttons (`buildActionPill`, `buildSegmentedTabs`,
  `buildMetricBadge`) whose labels are centered by the flexbox engine AFTER HarfBuzz glyph shaping
  (`shapeWidgetTree`), guaranteeing **zero `len * 0.55` character-width heuristics** and crisp optical
  centering in both Dark and Light themes.
-/
namespace LeanUI.Kit.Toolbar

open LeanUI
open LeanUI.Kit.Theme
open LeanUI.Kit.Icons

/-- Standard aligned topbar height (`35px` logical) matching Orb Desktop's `.topbar` & sidebar topbar. -/
def topbarHeightPx : Nat := 35

/-- Visual variant of a toolbar action pill. -/
inductive PillVariant where
  | quiet
  | subtle
  | primary
  | accent
  | danger
  deriving DecidableEq, Repr, Inhabited

/-- Specification for one toolbar button or pill. -/
structure ActionPillSpec where
  widgetId : Nat
  label : String := ""
  icon : String := ""
  variant : PillVariant := .subtle
  active : Bool := false
  hovered : Bool := false
  disabled : Bool := false
  tabular : Bool := false
  heightPx : Nat := 26
  deriving DecidableEq, Repr, Inhabited

/-- Build a HarfBuzz-centered action pill or icon-only `26×26` toolbar button.
Because `BoxStyle.row` has no hardcoded character-count `minWidth`/`maxWidth` override when `label`
is non-empty, `shapeWidgetTree` populates exact HarfBuzz glyph advances first and `layoutNode`
sizes & centers `[icon, label]` with sub-pixel accuracy! -/
def buildActionPill (theme : LeanUI.Theme) (spec : ActionPillSpec) : WidgetNode :=
  let pal := theme.palette
  let hSub := pxToSub spec.heightPx
  let (bg, fg, borderCol) : Color × Color × Color :=
    if spec.disabled then
      (0x00000000, pal.textFaint, 0x00000000)
    else match spec.variant with
      | .primary =>
        (pal.sendBg, pal.sendFg, 0x00000000)
      | .accent =>
        (pal.accentMuted, pal.accent, withAlpha pal.accent 0x55)
      | .danger =>
        let d := if theme.isDark then 0xF87171FF else 0xDC2626FF
        (withAlpha d 0x1E, d, withAlpha d 0x50)
      | .quiet =>
        let hoverBg :=
          if spec.active then (if theme.isDark then withAlpha pal.textPrimary 0x18 else withAlpha pal.textStrong 0x10)
          else if spec.hovered then (if theme.isDark then withAlpha pal.textPrimary 0x10 else withAlpha pal.textStrong 0x0A)
          else 0x00000000
        let col := if spec.active then pal.textStrong else if spec.hovered then pal.textPrimary else pal.textSecondary
        (hoverBg, col, 0x00000000)
      | .subtle =>
        let fill :=
          if spec.active then pal.elevatedSurface
          else if spec.hovered then (if theme.isDark then withAlpha pal.textPrimary 0x14 else withAlpha pal.textStrong 0x0C)
          else pal.surface
        let col := if spec.active || spec.hovered then pal.textStrong else pal.textPrimary
        (fill, col, pal.borderSubtle)
  let border : BorderStyle :=
    if borderCol == 0 then BorderStyle.none
    else BorderStyle.uniform theme.borderWidth borderCol
  if spec.label.isEmpty then
    -- Crisp square icon button (`26×26` default)
    let raw :=
      WidgetNode.rrect
        (BoxStyle.row 0
          |>.withAlign .center
          |>.withJustify .center
          |>.withFixedSize hSub hSub)
        bg (CornerRadii.uniform (pxToSub 6)) border
        (if spec.icon.isEmpty then [] else [icon spec.icon fg 14])
        (some spec.widgetId)
    if spec.disabled then raw else WidgetNode.focusable spec.widgetId raw
  else
    let txtStyle : TextStyle :=
      if spec.tabular then tabularMonoText theme 12 16 fg
      else { (uiText theme fg (if spec.variant == .primary || spec.active then 500 else 400)) with
             sizeSub := pxToSub 12, lineHeightSub := pxToSub 16 }
    let children : List WidgetNode :=
      (if spec.icon.isEmpty then [] else [icon spec.icon fg 13]) ++
      [measuredLabel (pxToSub 16) [unshapedRun txtStyle spec.label]]
    let raw :=
      WidgetNode.rrect
        { BoxStyle.row (pxToSub 6) with
          align := .center
          justify := .center
          padding := Edges.xy (pxToSub 10) 0
          minHeight := hSub
          maxHeight := hSub }
        bg (CornerRadii.uniform (pxToSub 7)) border
        children
        (some spec.widgetId)
    if spec.disabled then raw else WidgetNode.focusable spec.widgetId raw

/-- One tab in a segmented filter control (e.g. `All | Favorites | RAW | Synced`). -/
structure SegmentedTab where
  widgetId : Nat
  id : String
  label : String
  icon : String := ""
  count : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- Build a quiet `ui-style` segmented tab pill group (`1px` `borderSubtle` track, active elevated pill). -/
def buildSegmentedTabs (theme : LeanUI.Theme) (tabs : List SegmentedTab) (activeId : String)
    (hoveredId : Option Nat := none) : WidgetNode :=
  let pal := theme.palette
  let tabNodes := tabs.map fun tab =>
    let isAct := tab.id == activeId
    let isHov := hoveredId == some tab.widgetId
    let bg : Color :=
      if isAct then (if theme.isDark then pal.elevatedSurface else 0xFFFFFFFF)
      else if isHov then (if theme.isDark then withAlpha pal.textPrimary 0x0E else withAlpha pal.textStrong 0x08)
      else 0x00000000
    let fg : Color := if isAct then pal.textStrong else if isHov then pal.textPrimary else pal.textMuted
    let border : BorderStyle :=
      if isAct && !theme.isDark then BorderStyle.uniform theme.borderWidth pal.borderSubtle
      else BorderStyle.none
    let lblStyle : TextStyle := { (uiText theme fg (if isAct then 500 else 400)) with
      sizeSub := pxToSub 12, lineHeightSub := pxToSub 16 }
    let cntNodes : List WidgetNode :=
      match tab.count with
      | none => []
      | some n =>
        let cStyle := tabularMonoText theme 11 15 (if isAct then pal.textSecondary else pal.textFaint)
        [measuredLabel (pxToSub 15) [unshapedRun cStyle (toString n)]]
    WidgetNode.focusable tab.widgetId <|
      WidgetNode.rrect
        { BoxStyle.row (pxToSub 5) with
          align := .center
          justify := .center
          padding := Edges.xy (pxToSub 9) 0
          minHeight := pxToSub 22
          maxHeight := pxToSub 22 }
        bg (CornerRadii.uniform (pxToSub 5)) border
        ((if tab.icon.isEmpty then [] else [icon tab.icon fg 12]) ++
         [measuredLabel (pxToSub 16) [unshapedRun lblStyle tab.label]] ++ cntNodes)
        (some tab.widgetId)
  WidgetNode.rrect
    { BoxStyle.row (pxToSub 2) with
      align := .center
      padding := Edges.all (pxToSub 2)
      minHeight := pxToSub 26
      maxHeight := pxToSub 26 }
    pal.surface (CornerRadii.uniform (pxToSub 7))
    (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
    tabNodes

/-- Build a quiet tabular `Lilex` telemetry/status pill (e.g. `"1,284 photos"`, `"USB-C · X-T5"`, `"3 selected"`). -/
def buildMetricBadge (theme : LeanUI.Theme) (text : String) (iconName : String := "")
    (tone : Option Color := none) : WidgetNode :=
  let pal := theme.palette
  let fg := tone.getD pal.textSecondary
  let bg := match tone with
    | some c => withAlpha c 0x1A
    | none => pal.surface
  let bd := match tone with
    | some c => withAlpha c 0x42
    | none => pal.borderSubtle
  let st := tabularMonoText theme 11 16 fg
  WidgetNode.rrect
    { BoxStyle.row (pxToSub 5) with
      align := .center
      justify := .center
      padding := Edges.xy (pxToSub 8) 0
      minHeight := pxToSub 22
      maxHeight := pxToSub 22 }
    bg (CornerRadii.uniform (pxToSub 6))
    (BorderStyle.uniform theme.borderWidth bd)
    ((if iconName.isEmpty then [] else [icon iconName fg 12]) ++
     [measuredLabel (pxToSub 16) [unshapedRun st text]])

/-- Build the `35px` main-stage topbar aligned pixel-for-pixel with `SidebarTree`'s `35px` header. -/
def buildStageTopbar (theme : LeanUI.Theme) (widthPx : Nat) (title : String)
    (subtitle : String := "") (leading : List WidgetNode := [])
    (center : List WidgetNode := []) (trailing : List WidgetNode := [])
    (useEditorialTitle : Bool := false) : WidgetNode :=
  let pal := theme.palette
  let wSub := pxToSub widthPx
  let hSub := pxToSub topbarHeightPx
  let titleStyle : TextStyle :=
    if useEditorialTitle then serifText theme 15 18 pal.textStrong 500
    else { (uiText theme pal.textStrong 500) with lineHeightSub := pxToSub 17 }
  let subNodes : List WidgetNode :=
    if subtitle.isEmpty then []
    else
      let sStyle := tabularMonoText theme 11 16 pal.textMuted
      [measuredLabel (pxToSub 16) [unshapedRun sStyle subtitle]]
  let leftCluster : WidgetNode :=
    WidgetNode.box
      (BoxStyle.row (pxToSub 8) |>.withAlign .center)
      (leading ++ [measuredLabel (pxToSub 18) [unshapedRun titleStyle title]] ++ subNodes)
  let midCluster : List WidgetNode :=
    if center.isEmpty then []
    else [WidgetNode.box (BoxStyle.row (pxToSub 8) |>.withAlign .center) center]
  let rightCluster : WidgetNode :=
    WidgetNode.box
      (BoxStyle.row (pxToSub 6) |>.withAlign .center)
      trailing
  WidgetNode.rrect
    (BoxStyle.row (pxToSub 12)
      |>.withAlign .center
      |>.withJustify .spaceBetween
      |>.withPadding (Edges.xy (pxToSub 14) 0)
      |>.withFixedSize wSub hSub)
    pal.header CornerRadii.zero
    { widths := Edges.trbl 0 0 theme.borderWidth 0, color := pal.borderSubtle }
    ([leftCluster] ++ midCluster ++ [rightCluster])

end LeanUI.Kit.Toolbar
