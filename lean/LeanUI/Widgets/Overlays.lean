import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.V2Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
/-!
# LeanUI.Widgets.Overlays — Modal `Dialog`, `Field`, `Select`, `Tooltip`, `Toast`, and `SearchDialog` (`0` FFI)

Pure declarative overlay and form control widgets:
- `Field` (labeled text input with validation error state & focus ring)
- `Select` (dropdown trigger + option popup list)
- `Tooltip` (floating rounded pill with elevation shadow)
- `Toast` (status notification card: `info`, `success`, `warning`, `error`)
- `Dialog` (modal dialog with backdrop scrim, elevation shadow, and focusable action buttons)
- `SearchDialog` (command palette / quick-switcher with active filter query, keyboard selection, and modal focus trap IDs)
- `SettingsRow` / `SettingsCard` (shared settings chrome for Orb Desktop, Scribe, Folio Photos, and Fuji Bridge)
-/
namespace LeanUI.Widgets

open LeanUI.V2

/-- Deterministic fallback `InlineRun` synthesizer for overlay labels and inputs. -/
@[inline] def overlaySynthRun (style : TextStyle) (text : String) : InlineRun :=
  let charAdv : SubPx := max (6 * subPerPx) (style.sizeSub / 2)
  let glyphs : List ShapedGlyph :=
    text.toList.mapIdx fun idx c => {
      glyphId := c.toNat
      cluster := idx
      xAdvance := charAdv
    }
  { glyphs := glyphs, style := style, allowBreakAfter := false, hardBreakAfter := false, isSynthetic := true }

/-- Specification for a labeled form `Field`. -/
structure FieldSpec where
  id : WidgetId
  label : String
  value : String := ""
  placeholder : String := ""
  errorText : Option String := none
  disabled : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Option item inside a `Select` dropdown. -/
structure SelectOption where
  value : String
  label : String
  optionWidgetId : WidgetId
  deriving DecidableEq, Repr, Inhabited

/-- Specification for a `Select` dropdown control. -/
structure SelectSpec where
  triggerId : WidgetId
  label : String := ""
  options : List SelectOption := []
  selectedIdx : Nat := 0
  isOpen : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Specification for a `Tooltip` overlay. -/
structure TooltipSpec where
  text : String
  shortcutHint : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Semantic severity level for a `Toast` notification. -/
inductive ToastKind where
  | info
  | success
  | warning
  | error
  deriving DecidableEq, Repr, Inhabited

/-- Specification for a `Toast` notification banner. -/
structure ToastSpec where
  id : WidgetId
  kind : ToastKind := .info
  title : String
  message : String := ""
  dismissButtonId : Option WidgetId := none
  deriving DecidableEq, Repr, Inhabited

/-- Specification for a modal `Dialog`. -/
structure DialogSpec where
  dialogId : WidgetId
  title : String
  description : String := ""
  confirmLabel : String := "Confirm"
  cancelLabel : String := "Cancel"
  confirmButtonId : WidgetId
  cancelButtonId : WidgetId
  dangerConfirm : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A single searchable command/mission item in a `SearchDialog`. -/
structure SearchItem where
  widgetId : WidgetId
  title : String
  subtitle : String := ""
  category : String := ""
  shortcut : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Specification for a modal `SearchDialog` (command palette / mission switcher). -/
structure SearchDialogSpec where
  inputWidgetId : WidgetId
  query : String := ""
  placeholder : String := "Search missions, commands, or files..."
  items : List SearchItem := []
  selectedIdx : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Trailing control of a shared settings row. -/
inductive SettingsControlKind where
  | toggle (on : Bool)
  | valuePill (text : String)
  | selectValue (label : String)
  | actionButton (label : String) (danger : Bool := false)
  deriving DecidableEq, Repr, Inhabited

/-- One row inside a shared settings card. -/
structure SettingsRowSpec where
  id : WidgetId
  title : String
  description : String := ""
  control : SettingsControlKind
  disabled : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Shared settings card: quiet `1px` border, surface fill, hairline rows. -/
structure SettingsCardSpec where
  cardId : Option WidgetId := none
  title : String
  subtitle : String := ""
  rows : List SettingsRowSpec := []
  deriving DecidableEq, Repr, Inhabited

/-- Quiet `1px` `--focus-border` (`0` outer halo). Unfocused controls keep their resting border. -/
@[inline] def quietFocusBorder (theme : Theme) (focused : Bool) (resting : Color) : BorderStyle :=
  if focused then
    BorderStyle.uniform (pxToSub quietFocusChrome.borderWidth) theme.palette.focusRing
  else
    BorderStyle.uniform theme.borderWidth resting

/-- `true` when `focusedId` is the control that should draw the quiet focus border. -/
@[inline] def isQuietFocused (focusedId : Option WidgetId) (id : WidgetId) : Bool :=
  match focusedId with
  | some fid => fid == id
  | none => false

/-- Focus-aware `Field`. `focusedId = none` matches the unfocused resting border. -/
def buildFieldWidgetCore (theme : Theme) (availW : SubPx) (spec : FieldSpec)
    (focusedId : Option WidgetId := none) : WidgetNode :=
  let pal := theme.palette
  let labelH : SubPx := pxToSub 18
  let inputH : SubPx := pxToSub 34
  let restingCol :=
    match spec.errorText with
    | some _ => pal.danger
    | none   => pal.border
  let inputBorder := quietFocusBorder theme (isQuietFocused focusedId spec.id) restingCol
  let labelNode : WidgetNode :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize availW labelH)
      theme.typo.lineTight
      [overlaySynthRun (Theme.secondaryText theme) spec.label]
  let displayStr := if spec.value.isEmpty then spec.placeholder else spec.value
  let textCol := if spec.value.isEmpty then pal.textMuted else pal.textPrimary
  let inputTextStyle : TextStyle := { (Theme.bodyText theme) with color := textCol }
  let inputBoxRaw : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 10) (pxToSub 6))
        |>.withFixedSize availW inputH)
      pal.surface
      (CornerRadii.uniform theme.radiusSm)
      inputBorder
      [WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize (availW - pxToSub 20) (pxToSub 20))
        theme.typo.lineBase
        [overlaySynthRun inputTextStyle displayStr]]
      (some spec.id)
  let inputBox :=
    if spec.disabled then inputBoxRaw
    else WidgetNode.focusable spec.id inputBoxRaw
  match spec.errorText with
  | none =>
    WidgetNode.box
      (BoxStyle.col (pxToSub 4) |>.withFixedSize availW (labelH + inputH + pxToSub 4))
      [labelNode, inputBox]
  | some err =>
    let errStyle : TextStyle := { (Theme.mutedText theme) with color := pal.danger }
    let errNode : WidgetNode :=
      WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize availW (pxToSub 16))
        theme.typo.lineTight
        [overlaySynthRun errStyle err]
    WidgetNode.box
      (BoxStyle.col (pxToSub 4) |>.withFixedSize availW (labelH + inputH + pxToSub 24))
      [labelNode, inputBox, errNode]

/-- Build a labeled form `Field` widget with focusable input box and optional validation message. -/
def buildFieldWidget (theme : Theme) (availW : SubPx) (spec : FieldSpec) : WidgetNode :=
  buildFieldWidgetCore theme availW spec none

/-- Focus-aware `Select`. `focusedId = none` matches the unfocused resting border. -/
def buildSelectWidgetCore (theme : Theme) (availW : SubPx) (spec : SelectSpec)
    (focusedId : Option WidgetId := none) : WidgetNode :=
  let pal := theme.palette
  let triggerH : SubPx := pxToSub 34
  let selectedLabel :=
    match spec.options[spec.selectedIdx]? with
    | some opt => opt.label
    | none => "Select..."
  let triggerTextStyle := Theme.bodyText theme
  let caretStyle := Theme.mutedText theme
  let triggerNode : WidgetNode :=
    WidgetNode.focusable spec.triggerId <|
      WidgetNode.rrect
        (BoxStyle.row (pxToSub 8)
          |>.withAlign .center
          |>.withJustify .spaceBetween
          |>.withPadding (Edges.xy (pxToSub 10) (pxToSub 6))
          |>.withFixedSize availW triggerH)
        pal.surface
        (CornerRadii.uniform theme.radiusSm)
        (quietFocusBorder theme (isQuietFocused focusedId spec.triggerId) pal.border)
        [ WidgetNode.text
            (BoxStyle.row 0 |>.withFixedSize (availW - pxToSub 44) (pxToSub 20))
            theme.typo.lineBase
            [overlaySynthRun triggerTextStyle selectedLabel]
        , WidgetNode.text
            (BoxStyle.row 0 |>.withFixedSize (pxToSub 16) (pxToSub 16))
            theme.typo.lineTight
            [overlaySynthRun caretStyle (if spec.isOpen then "▴" else "▾")]
        ]
  if !spec.isOpen then
    triggerNode
  else
    let optH : SubPx := pxToSub 30
    let menuH : SubPx := max optH (spec.options.length * optH + pxToSub 8)
    let optRows : List WidgetNode :=
      spec.options.mapIdx fun idx opt =>
        let isSelected := idx == spec.selectedIdx
        let rowBg := if isSelected then pal.accentMuted else pal.elevatedSurface
        let rowFg := if isSelected then pal.accent else pal.textPrimary
        let optStyle : TextStyle := { (Theme.bodyText theme) with color := rowFg }
        let optFocused := isQuietFocused focusedId opt.optionWidgetId
        WidgetNode.focusable opt.optionWidgetId <|
          WidgetNode.rrect
            (BoxStyle.row 0
              |>.withAlign .center
              |>.withPadding (Edges.xy (pxToSub 10) (pxToSub 4))
              |>.withFixedSize (availW - pxToSub 8) optH)
            rowBg
            (CornerRadii.uniform theme.radiusSm)
            (if optFocused then
              quietFocusBorder theme true pal.border
            else
              BorderStyle.none)
            [WidgetNode.text
              (BoxStyle.row 0 |>.withFixedSize (availW - pxToSub 28) (pxToSub 18))
              theme.typo.lineTight
              [overlaySynthRun optStyle opt.label]]
    let menuShadow : ShadowStyle := {
      offsetX := 0
      offsetY := Int.ofNat (pxToSub 4)
      blur := pxToSub 10
      spread := 0
      color := pal.shadowColor
    }
    let menuBox : WidgetNode :=
      WidgetNode.box
        (BoxStyle.col 0
          |>.withPadding (Edges.all (pxToSub 4))
          |>.withFixedSize availW menuH
          |>.withBg pal.elevatedSurface
          |>.withRadius theme.radiusMd
          |>.withBorder theme.borderWidth pal.border
          |>.withShadow menuShadow)
        optRows
    WidgetNode.box
      (BoxStyle.col (pxToSub 4) |>.withFixedSize availW (triggerH + menuH + pxToSub 4))
      [triggerNode, menuBox]

/-- Build a `Select` dropdown widget (trigger button + expanded menu when `spec.isOpen = true`). -/
def buildSelectWidget (theme : Theme) (availW : SubPx) (spec : SelectSpec) : WidgetNode :=
  buildSelectWidgetCore theme availW spec none

/-- Build a floating `Tooltip` pill widget with elevation shadow. -/
def buildTooltipWidget (theme : Theme) (spec : TooltipSpec) : WidgetNode :=
  let pal := theme.palette
  let labelStyle := Theme.secondaryText theme
  let hintStyle := Theme.mutedText theme
  let textLen := spec.text.length + spec.shortcutHint.length
  let pillW : SubPx := pxToSub (max 80 (textLen * 7 + 24))
  let pillH : SubPx := pxToSub 28
  let sh : ShadowStyle := {
    offsetX := 0
    offsetY := Int.ofNat (pxToSub 2)
    blur := pxToSub 6
    spread := 0
    color := pal.shadowColor
  }
  let contentRuns :=
    if spec.shortcutHint.isEmpty then
      [overlaySynthRun labelStyle spec.text]
    else
      [overlaySynthRun labelStyle (spec.text ++ "  "), overlaySynthRun hintStyle spec.shortcutHint]
  WidgetNode.box
    (BoxStyle.row 0
      |>.withAlign .center
      |>.withPadding (Edges.xy (pxToSub 10) (pxToSub 5))
      |>.withFixedSize pillW pillH
      |>.withBg pal.elevatedSurface
      |>.withRadius theme.radiusSm
      |>.withBorder theme.borderWidth pal.border
      |>.withShadow sh)
    [WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize (pillW - pxToSub 20) (pxToSub 18))
      theme.typo.lineTight
      contentRuns]

/-- Accent border color for a `ToastKind`. -/
@[inline] def toastAccentColor (pal : Palette) : ToastKind → Color
  | .info    => pal.accent
  | .success => pal.success
  | .warning => pal.warning
  | .error   => pal.danger

/-- Build a `Toast` notification banner widget with accent border and optional dismiss button. -/
def buildToastWidget (theme : Theme) (availW : SubPx) (spec : ToastSpec) : WidgetNode :=
  let pal := theme.palette
  let toastH : SubPx := if spec.message.isEmpty then pxToSub 40 else pxToSub 58
  let accentCol := toastAccentColor pal spec.kind
  let titleStyle : TextStyle := { (Theme.bodyText theme) with weight := 600 }
  let msgStyle := Theme.secondaryText theme
  let textW := availW - pxToSub 56
  let textChildren : List WidgetNode :=
    if spec.message.isEmpty then
      [WidgetNode.text (BoxStyle.row 0 |>.withFixedSize textW (pxToSub 20)) theme.typo.lineBase
        [overlaySynthRun titleStyle spec.title]]
    else
      [ WidgetNode.text (BoxStyle.row 0 |>.withFixedSize textW (pxToSub 20)) theme.typo.lineBase
          [overlaySynthRun titleStyle spec.title]
      , WidgetNode.text (BoxStyle.row 0 |>.withFixedSize textW (pxToSub 18)) theme.typo.lineTight
          [overlaySynthRun msgStyle spec.message]
      ]
  let textCol : WidgetNode :=
    WidgetNode.box
      (BoxStyle.col (pxToSub 2) |>.withFixedSize textW (toastH - pxToSub 16))
      textChildren
  let rowChildren : List WidgetNode :=
    match spec.dismissButtonId with
    | none => [textCol]
    | some btnId =>
      let dismissBtn :=
        WidgetNode.focusable btnId <|
          WidgetNode.rrect
            (BoxStyle.row 0 |>.withAlign .center |>.withJustify .center |>.withFixedSize (pxToSub 24) (pxToSub 24))
            pal.surface
            (CornerRadii.uniform theme.radiusSm)
            (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
            [WidgetNode.text (BoxStyle.row 0 |>.withFixedSize (pxToSub 12) (pxToSub 14)) theme.typo.lineTight
              [overlaySynthRun (Theme.mutedText theme) "×"]]
      [textCol, dismissBtn]
  let sh : ShadowStyle := {
    offsetX := 0
    offsetY := Int.ofNat (pxToSub 4)
    blur := pxToSub 10
    spread := 0
    color := pal.shadowColor
  }
  WidgetNode.box
    (BoxStyle.row (pxToSub 8)
      |>.withAlign .center
      |>.withJustify .spaceBetween
      |>.withPadding (Edges.xy (pxToSub 12) (pxToSub 8))
      |>.withFixedSize availW toastH
      |>.withBg pal.elevatedSurface
      |>.withRadius theme.radiusMd
      |>.withBorder theme.borderWidth accentCol
      |>.withShadow sh)
    rowChildren
    (some spec.id)

/-- Return the modal focus trap `List EntityId` for a `DialogSpec`. -/
@[inline] def dialogTrapIds (spec : DialogSpec) : List EntityId :=
  [spec.cancelButtonId, spec.confirmButtonId]

/-- Build a modal `Dialog` widget with semi-transparent backdrop scrim, elevation shadow,
and focusable Cancel / Confirm buttons. -/
def buildDialogWidgetCore (theme : Theme) (viewportW viewportH : SubPx)
    (spec : DialogSpec) (bodyChildren : List WidgetNode := [])
    (focusedId : Option WidgetId := none) : WidgetNode :=
  let pal := theme.palette
  let dialogW : SubPx := min (pxToSub 460) (viewportW - pxToSub 40)
  let innerW : SubPx := dialogW - pxToSub 32
  let dialogH : SubPx := pxToSub (168 + bodyChildren.length * 40)
  let titleNode : WidgetNode :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize innerW (pxToSub 24))
      theme.typo.lineHeading
      [overlaySynthRun (Theme.headingText theme) spec.title]
  let descNode : WidgetNode :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize innerW (pxToSub 36))
      theme.typo.lineBase
      [overlaySynthRun (Theme.secondaryText theme) spec.description]
  let cancelBtn : WidgetNode :=
    WidgetNode.focusable spec.cancelButtonId <|
      WidgetNode.rrect
        (BoxStyle.row 0
          |>.withAlign .center
          |>.withJustify .center
          |>.withPadding (Edges.xy (pxToSub 14) (pxToSub 6))
          |>.withFixedSize (pxToSub 88) (pxToSub 34))
        pal.surface
        (CornerRadii.uniform theme.radiusSm)
        (quietFocusBorder theme (isQuietFocused focusedId spec.cancelButtonId) pal.border)
        [WidgetNode.text (BoxStyle.row 0 |>.withFixedSize (pxToSub 60) (pxToSub 18)) theme.typo.lineBase
          [overlaySynthRun (Theme.bodyText theme) spec.cancelLabel]]
  let confirmBg := if spec.dangerConfirm then pal.danger else pal.accent
  let confirmFocused := isQuietFocused focusedId spec.confirmButtonId
  let confirmBtn : WidgetNode :=
    WidgetNode.focusable spec.confirmButtonId <|
      WidgetNode.rrect
        (BoxStyle.row 0
          |>.withAlign .center
          |>.withJustify .center
          |>.withPadding (Edges.xy (pxToSub 14) (pxToSub 6))
          |>.withFixedSize (pxToSub 96) (pxToSub 34))
        confirmBg
        (CornerRadii.uniform theme.radiusSm)
        (if confirmFocused then
          quietFocusBorder theme true pal.border
        else
          BorderStyle.none)
        [WidgetNode.text (BoxStyle.row 0 |>.withFixedSize (pxToSub 68) (pxToSub 18)) theme.typo.lineBase
          [overlaySynthRun { (Theme.bodyText theme) with weight := 600 } spec.confirmLabel]]
  let footerRow : WidgetNode :=
    WidgetNode.box
      (BoxStyle.row (pxToSub 10)
        |>.withAlign .center
        |>.withJustify .end_
        |>.withFixedSize innerW (pxToSub 38))
      [cancelBtn, confirmBtn]
  let sh : ShadowStyle := {
    offsetX := 0
    offsetY := Int.ofNat (pxToSub 8)
    blur := pxToSub 20
    spread := 0
    color := pal.shadowColor
  }
  let dialogCard : WidgetNode :=
    WidgetNode.box
      (BoxStyle.col (pxToSub 12)
        |>.withPadding (Edges.all (pxToSub 16))
        |>.withFixedSize dialogW dialogH
        |>.withBg pal.elevatedSurface
        |>.withRadius theme.radiusLg
        |>.withBorder theme.borderWidth pal.border
        |>.withShadow sh)
      ([titleNode, descNode] ++ bodyChildren ++ [footerRow])
      (some spec.dialogId)
  WidgetNode.box
    (BoxStyle.row 0
      |>.withAlign .center
      |>.withJustify .center
      |>.withFixedSize viewportW viewportH
      |>.withBg 0x00000088)
    [dialogCard]

/-- Build a modal `Dialog` widget with semi-transparent backdrop scrim, elevation shadow,
and focusable Cancel / Confirm buttons. -/
def buildDialogWidget (theme : Theme) (viewportW viewportH : SubPx)
    (spec : DialogSpec) (bodyChildren : List WidgetNode := []) : WidgetNode :=
  buildDialogWidgetCore theme viewportW viewportH spec bodyChildren none

/-- Case-insensitive substring containment check for filtering `SearchDialog` items. -/
def containsSubstrCI (haystack needle : String) : Bool :=
  if needle.isEmpty then true
  else
    let h := haystack.toLower.toList
    let n := needle.toLower.toList
    let rec startsWith : List Char → List Char → Bool
      | _, [] => true
      | [], _ :: _ => false
      | c1 :: r1, c2 :: r2 => c1 == c2 && startsWith r1 r2
    let rec loop : List Char → Bool
      | [] => false
      | c :: rest => startsWith (c :: rest) n || loop rest
    loop h

/-- Filter `SearchDialogSpec.items` by `spec.query` matching `title`, `subtitle`, or `category`. -/
def filterSearchItems (spec : SearchDialogSpec) : List SearchItem :=
  if spec.query.isEmpty then spec.items
  else
    spec.items.filter fun it =>
      containsSubstrCI it.title spec.query ||
      containsSubstrCI it.subtitle spec.query ||
      containsSubstrCI it.category spec.query

/-- Compute the modal focus trap `List EntityId` for a `SearchDialogSpec`
(search input widget ID followed by all visible filtered item widget IDs). -/
def searchDialogTrapIds (spec : SearchDialogSpec) : List EntityId :=
  let visible := filterSearchItems spec
  spec.inputWidgetId :: visible.map (·.widgetId)

/-- Move the command-palette selection by `delta`, clamped with `LeanUI.V2.clampPaletteIndex`. -/
def moveSearchSelection (spec : SearchDialogSpec) (delta : Int) : SearchDialogSpec :=
  let visible := filterSearchItems spec
  let count := visible.length
  let cur := clampPaletteIndex count spec.selectedIdx
  let next :=
    if delta >= 0 then cur + delta.toNat
    else cur - min cur delta.natAbs
  { spec with selectedIdx := clampPaletteIndex count next }

/-- Replace the palette query and reclamp the active row onto the filtered list. -/
def filterSearchDialog (spec : SearchDialogSpec) (query : String) : SearchDialogSpec :=
  let next := { spec with query := query }
  let count := (filterSearchItems next).length
  { next with selectedIdx := clampPaletteIndex count next.selectedIdx }

/-- Push `trapIds` onto `fs.traps` and request the first admitted id, so `FocusState.Confined` holds. -/
def confineModalFocus (fs : FocusState) (trapIds : List WidgetId) : FocusState :=
  let opened := fs.pushTrap trapIds
  match trapIds.find? (opened.admits ·) with
  | some id => opened.request id
  | none => opened

/-- Focus-aware `SearchDialog`. `focusedId = none` keeps the resting accent input border. -/
def buildSearchDialogWidgetCore (theme : Theme) (cardW : SubPx) (spec : SearchDialogSpec)
    (focusedId : Option WidgetId := none) : WidgetNode :=
  let pal := theme.palette
  let visibleItems := filterSearchItems spec
  let clampedIdx := clampPaletteIndex visibleItems.length spec.selectedIdx
  let inputH : SubPx := pxToSub 40
  let itemH : SubPx := pxToSub 38
  let listH : SubPx := max itemH (visibleItems.length * itemH + pxToSub 8)
  let totalH : SubPx := inputH + listH + pxToSub 16
  let innerW : SubPx := cardW - pxToSub 16

  let queryDisplay := if spec.query.isEmpty then spec.placeholder else spec.query
  let queryColor := if spec.query.isEmpty then pal.textMuted else pal.textPrimary
  let queryStyle : TextStyle := { (Theme.bodyText theme) with color := queryColor }
  let inputBar : WidgetNode :=
    WidgetNode.focusable spec.inputWidgetId <|
      WidgetNode.rrect
        (BoxStyle.row (pxToSub 8)
          |>.withAlign .center
          |>.withPadding (Edges.xy (pxToSub 12) (pxToSub 8))
          |>.withFixedSize innerW inputH)
        pal.surface
        (CornerRadii.uniform theme.radiusSm)
        (quietFocusBorder theme (isQuietFocused focusedId spec.inputWidgetId) pal.accent)
        [WidgetNode.text
          (BoxStyle.row 0 |>.withFixedSize (innerW - pxToSub 24) (pxToSub 20))
          theme.typo.lineBase
          [overlaySynthRun queryStyle ("⌕ " ++ queryDisplay)]]

  let itemNodes : List WidgetNode :=
    visibleItems.mapIdx fun idx it =>
      let isSelected := idx == clampedIdx
      let rowFocused := isQuietFocused focusedId it.widgetId
      let rowBg := if isSelected then pal.accentMuted else pal.elevatedSurface
      let rowBorder :=
        if rowFocused then quietFocusBorder theme true pal.border
        else if isSelected then BorderStyle.uniform theme.borderWidth pal.accent
        else BorderStyle.none
      let titleStyle : TextStyle := {
        (Theme.bodyText theme) with
        weight := if isSelected then 600 else 400
        color := pal.textPrimary
      }
      let subStyle := Theme.mutedText theme
      let labelRuns :=
        if it.subtitle.isEmpty then [overlaySynthRun titleStyle it.title]
        else [overlaySynthRun titleStyle (it.title ++ "  "), overlaySynthRun subStyle it.subtitle]
      let leftText :=
        WidgetNode.text
          (BoxStyle.row 0 |>.withFixedSize (innerW - pxToSub 92) (pxToSub 20))
          theme.typo.lineBase
          labelRuns
      let rightBadge :=
        WidgetNode.rrect
          (BoxStyle.row 0
            |>.withAlign .center
            |>.withJustify .center
            |>.withFixedSize (pxToSub 64) (pxToSub 22))
          pal.surface
          (CornerRadii.uniform theme.radiusSm)
          (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
          [WidgetNode.text
            (BoxStyle.row 0 |>.withFixedSize (pxToSub 52) (pxToSub 16))
            theme.typo.lineTight
            [overlaySynthRun subStyle (if it.shortcut.isEmpty then it.category else it.shortcut)]]
      WidgetNode.focusable it.widgetId <|
        WidgetNode.rrect
          (BoxStyle.row (pxToSub 8)
            |>.withAlign .center
            |>.withJustify .spaceBetween
            |>.withPadding (Edges.xy (pxToSub 10) (pxToSub 6))
            |>.withFixedSize innerW itemH)
          rowBg
          (CornerRadii.uniform theme.radiusSm)
          rowBorder
          [leftText, rightBadge]

  let sh : ShadowStyle := {
    offsetX := 0
    offsetY := Int.ofNat (pxToSub 6)
    blur := pxToSub 16
    spread := 0
    color := pal.shadowColor
  }
  WidgetNode.box
    (BoxStyle.col (pxToSub 6)
      |>.withPadding (Edges.all (pxToSub 8))
      |>.withFixedSize cardW totalH
      |>.withBg pal.elevatedSurface
      |>.withRadius theme.radiusLg
      |>.withBorder theme.borderWidth pal.border
      |>.withShadow sh)
    (inputBar :: itemNodes)

/-- Build a `SearchDialog` (command palette / mission quick-switcher) widget with active filter query,
keyboard selection highlight, shortcut badges, and elevation shadow. -/
def buildSearchDialogWidget (theme : Theme) (cardW : SubPx) (spec : SearchDialogSpec) : WidgetNode :=
  buildSearchDialogWidgetCore theme cardW spec none

/-- Trailing control of a settings row: toggle pill, Lilex value pill, select, or action. -/
def buildSettingsControl (theme : Theme) (spec : SettingsRowSpec)
    (focusedId : Option WidgetId) : WidgetNode :=
  let pal := theme.palette
  let focused := isQuietFocused focusedId spec.id
  let mono : TextStyle := { (Theme.codeText theme) with sizeSub := theme.typo.xs }
  match spec.control with
  | .toggle on =>
    let trackW : SubPx := pxToSub 36
    let trackH : SubPx := pxToSub 20
    let knob : SubPx := pxToSub 14
    let trackCol :=
      if spec.disabled then pal.borderSubtle
      else if on then pal.accent
      else pal.border
    let knobNode : WidgetNode :=
      WidgetNode.rrect
        (BoxStyle.row 0 |>.withFixedSize knob knob)
        pal.surface
        (CornerRadii.uniform (pxToSub 7))
        BorderStyle.none
        []
    let track : WidgetNode :=
      WidgetNode.rrect
        (BoxStyle.row 0
          |>.withAlign .center
          |>.withJustify (if on then .end_ else .start)
          |>.withPadding (Edges.xy (pxToSub 3) (pxToSub 3))
          |>.withFixedSize trackW trackH)
        trackCol
        (CornerRadii.uniform (pxToSub 10))
        (quietFocusBorder theme focused pal.border)
        [knobNode]
    if spec.disabled then track else WidgetNode.focusable spec.id track
  | .valuePill text =>
    let pillW : SubPx := pxToSub (max 48 (text.length * 7 + 16))
    let pill : WidgetNode :=
      WidgetNode.rrect
        (BoxStyle.row 0
          |>.withAlign .center
          |>.withJustify .center
          |>.withPadding (Edges.xy (pxToSub 8) (pxToSub 2))
          |>.withFixedSize pillW (pxToSub 22))
        pal.elevatedSurface
        (CornerRadii.uniform theme.radiusSm)
        (quietFocusBorder theme focused pal.border)
        [WidgetNode.text
          (BoxStyle.row 0 |>.withFixedSize (pillW - pxToSub 16) (pxToSub 16))
          theme.typo.lineTight
          [overlaySynthRun mono text]]
    if spec.disabled then pill else WidgetNode.focusable spec.id pill
  | .selectValue label =>
    let pillW : SubPx := pxToSub (max 72 (label.length * 7 + 28))
    let pill : WidgetNode :=
      WidgetNode.rrect
        (BoxStyle.row (pxToSub 6)
          |>.withAlign .center
          |>.withJustify .spaceBetween
          |>.withPadding (Edges.xy (pxToSub 8) (pxToSub 2))
          |>.withFixedSize pillW (pxToSub 26))
        pal.surface
        (CornerRadii.uniform theme.radiusSm)
        (quietFocusBorder theme focused pal.border)
        [ WidgetNode.text
            (BoxStyle.row 0 |>.withFixedSize (pillW - pxToSub 28) (pxToSub 16))
            theme.typo.lineTight
            [overlaySynthRun (Theme.secondaryText theme) label]
        , WidgetNode.text
            (BoxStyle.row 0 |>.withFixedSize (pxToSub 12) (pxToSub 14))
            theme.typo.lineTight
            [overlaySynthRun (Theme.mutedText theme) "▾"]
        ]
    if spec.disabled then pill else WidgetNode.focusable spec.id pill
  | .actionButton label danger =>
    let btnW : SubPx := pxToSub (max 72 (label.length * 7 + 24))
    let btnBg := if danger then pal.danger else pal.surface
    let btnFg : TextStyle :=
      if danger then { (Theme.bodyText theme) with color := pal.surface, weight := 600 }
      else Theme.bodyText theme
    let btnBorder :=
      if danger && !focused then BorderStyle.none
      else quietFocusBorder theme focused (if danger then pal.danger else pal.border)
    let btn : WidgetNode :=
      WidgetNode.rrect
        (BoxStyle.row 0
          |>.withAlign .center
          |>.withJustify .center
          |>.withPadding (Edges.xy (pxToSub 10) (pxToSub 4))
          |>.withFixedSize btnW (pxToSub 28))
        btnBg
        (CornerRadii.uniform theme.radiusSm)
        btnBorder
        [WidgetNode.text
          (BoxStyle.row 0 |>.withFixedSize (btnW - pxToSub 20) (pxToSub 16))
          theme.typo.lineTight
          [overlaySynthRun btnFg label]]
    if spec.disabled then btn else WidgetNode.focusable spec.id btn

/-- One settings row: title, optional description, trailing control, and a `1px` hairline. -/
def buildSettingsRowWidget (theme : Theme) (availW : SubPx) (spec : SettingsRowSpec)
    (focusedId : Option WidgetId := none) (hairline : Bool := true) : WidgetNode :=
  let pal := theme.palette
  let textW : SubPx := availW - pxToSub 160
  let titleStyle : TextStyle :=
    { (Theme.bodyText theme) with
      color := if spec.disabled then pal.textMuted else pal.textPrimary }
  let titleNode : WidgetNode :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize textW (pxToSub 20))
      theme.typo.lineBase
      [overlaySynthRun titleStyle spec.title]
  let copy : WidgetNode :=
    if spec.description.isEmpty then
      titleNode
    else
      let descNode : WidgetNode :=
        WidgetNode.text
          (BoxStyle.row 0 |>.withFixedSize textW (pxToSub 16))
          theme.typo.lineTight
          [overlaySynthRun (Theme.mutedText theme) spec.description]
      WidgetNode.box
        (BoxStyle.col (pxToSub 2) |>.withFixedSize textW (pxToSub 38))
        [titleNode, descNode]
  let rowH : SubPx := if spec.description.isEmpty then pxToSub 44 else pxToSub 58
  let control := buildSettingsControl theme spec focusedId
  let row : WidgetNode :=
    WidgetNode.box
      (BoxStyle.row (pxToSub 12)
        |>.withAlign .center
        |>.withJustify .spaceBetween
        |>.withPadding (Edges.xy (pxToSub 14) (pxToSub 8))
        |>.withFixedSize availW rowH)
      [copy, control]
  if !hairline then
    row
  else
    let line : WidgetNode :=
      WidgetNode.box
        (BoxStyle.row 0
          |>.withFixedSize (availW - pxToSub 28) (pxToSub 1)
          |>.withBg pal.border)
        []
    WidgetNode.box
      (BoxStyle.col 0 |>.withAlign .center |>.withFixedSize availW (rowH + pxToSub 1))
      [row, line]

/-- Settings card: `1px` `pal.border`, `pal.surface` fill, hairlines between rows, quiet focus. -/
def buildSettingsCardWidget (theme : Theme) (availW : SubPx) (spec : SettingsCardSpec)
    (focusedId : Option WidgetId := none) : WidgetNode :=
  let pal := theme.palette
  let innerW : SubPx := availW - pxToSub 2
  let headerH : SubPx := if spec.subtitle.isEmpty then pxToSub 36 else pxToSub 52
  let titleNode : WidgetNode :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize (innerW - pxToSub 28) (pxToSub 20))
      theme.typo.lineBase
      [overlaySynthRun { (Theme.bodyText theme) with weight := 600 } spec.title]
  let header : WidgetNode :=
    if spec.subtitle.isEmpty then
      WidgetNode.box
        (BoxStyle.row 0
          |>.withAlign .center
          |>.withPadding (Edges.xy (pxToSub 14) (pxToSub 8))
          |>.withFixedSize innerW headerH)
        [titleNode]
    else
      let subNode : WidgetNode :=
        WidgetNode.text
          (BoxStyle.row 0 |>.withFixedSize (innerW - pxToSub 28) (pxToSub 16))
          theme.typo.lineTight
          [overlaySynthRun (Theme.mutedText theme) spec.subtitle]
      WidgetNode.box
        (BoxStyle.col (pxToSub 2)
          |>.withPadding (Edges.xy (pxToSub 14) (pxToSub 8))
          |>.withFixedSize innerW headerH)
        [titleNode, subNode]
  let last := spec.rows.length
  let rowNodes : List WidgetNode :=
    spec.rows.mapIdx fun idx row =>
      buildSettingsRowWidget theme innerW row focusedId (idx + 1 != last)
  let rowsH : SubPx :=
    spec.rows.foldl (fun acc row =>
      acc + (if row.description.isEmpty then pxToSub 44 else pxToSub 58) + pxToSub 1) 0
  let hairlineTrim : SubPx := if spec.rows.isEmpty then 0 else pxToSub 1
  let cardH : SubPx := headerH + rowsH - hairlineTrim + pxToSub 2
  WidgetNode.box
    (BoxStyle.col 0
      |>.withFixedSize availW cardH
      |>.withBg pal.surface
      |>.withRadius theme.radiusMd
      |>.withBorder (pxToSub 1) pal.border)
    (header :: rowNodes)
    spec.cardId

end LeanUI.Widgets
