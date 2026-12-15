import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Kit.Theme
import LeanUI.Kit.Icons
/-!
# LeanUI.Kit.CommandPalette — `560px` `Cmd+K` / `Cmd+Shift+F` Quick-Jump Palette with IME Preedit (`0` FFI)

Reusable native modal command & search palette shared across Orb, Scribe, Folio Photos, and Fuji Bridge:
- `560px` centered card over a subtle scrim (`0x00000048` Dark / `0x00000024` Light), frosted card
  surface (`0x1E1E1ED8` Dark / `0xF6F6F4E2` Light) with `1px` `pal.border` and `10px` radius.
- Live IME composition preedit underlined in `pal.accent`, full `Select-All` highlight, `Esc` keycap
  badge, `42px` result rows with leading vector icon, title, subtitle, and trailing shortcut pill,
  plus a `28px` keyboard hint & tabular match-count footer.
-/
namespace LeanUI.Kit.CommandPalette

open LeanUI
open LeanUI.Kit.Theme
open LeanUI.Kit.Icons

/-- Reserved hit-region ID for the modal card bounds (used to distinguish inside clicks from scrim dismiss). -/
def paletteCardHitId : Nat := 910000

/-- Base hit-region ID for visible palette result rows (`910100 + visibleIndex`). -/
def paletteRowHitBase : Nat := 910100

/-- One searchable/actionable command or item in the palette. -/
structure PaletteItem where
  id : String
  title : String
  subtitle : String := ""
  icon : String := "search"
  shortcut : String := ""
  iconColor : Option Color := none
  keywords : String := ""
  deriving Repr, BEq, Inhabited

/-- Pure state of the Command Palette (`Cmd+K` / `Cmd+Shift+F`). -/
structure PaletteState where
  isOpen : Bool := false
  query : String := ""
  preedit : String := ""
  selectedIdx : Nat := 0
  selectedAll : Bool := false
  placeholder : String := "Search notes, photos, or commands…"
  deriving Repr, BEq, Inhabited

namespace PaletteState

/-- Substring / token filter ranking exact prefix matches ahead of general substring matches. -/
def filterItems (st : PaletteState) (catalog : Array PaletteItem) : Array PaletteItem :=
  let q := st.query.trimAscii.toString.toLower
  if q.isEmpty then catalog
  else
    let tokens := (q.splitOn " ").filter (!·.isEmpty)
    let matchesAll (it : PaletteItem) : Bool :=
      let hay := (it.title ++ " " ++ it.subtitle ++ " " ++ it.keywords).toLower
      tokens.all fun tok => (hay.splitOn tok).length > 1
    let matched := catalog.filter matchesAll
    let (prefixes, rest) := matched.partition fun it => it.title.toLower.startsWith q
    prefixes ++ rest

def openFresh (st : PaletteState) (placeholder : Option String := none) : PaletteState :=
  { st with
    isOpen := true
    query := ""
    preedit := ""
    selectedIdx := 0
    selectedAll := false
    placeholder := placeholder.getD st.placeholder }

def close (st : PaletteState) : PaletteState :=
  { st with
    isOpen := false
    preedit := ""
    selectedAll := false }

def insertText (st : PaletteState) (raw : String) : PaletteState :=
  if !st.isOpen then st
  else
    let clean := String.ofList (raw.toList.filter fun c => c.toNat ≥ 0x20 && c.toNat != 0x7f)
    if clean.isEmpty then { st with preedit := "" }
    else
      let base := if st.selectedAll then "" else st.query
      let full := (base ++ clean).toList
      let fullArr := full.toArray
      let capLen := if fullArr.size ≤ 240 then fullArr.size else snapToGraphemeStart fullArr 240
      let nextQ := String.ofList (full.take capLen)
      { st with
        query := nextQ
        preedit := ""
        selectedIdx := 0
        selectedAll := false }

def setPreedit (st : PaletteState) (pre : String) : PaletteState :=
  if !st.isOpen then st else { st with preedit := pre }

/-- Step `selectedIdx` via mouse wheel / touchpad vertical scroll over an open Command Palette. -/
def onScroll (st : PaletteState) (filteredCount : Nat) (dySub : Int) : PaletteState :=
  if !st.isOpen || filteredCount == 0 || dySub == 0 then st
  else
    let cur := min st.selectedIdx (filteredCount - 1)
    let next :=
      if dySub > 0 then min (filteredCount - 1) (cur + 1)
      else cur - min 1 cur
    { st with selectedIdx := next }

/-- Pure key reducer while open (or shortcut check when closed).
Returns `(nextState, activatedItem?, consumed)`. -/
def onKey (st : PaletteState) (filtered : Array PaletteItem) (sym mods : UInt32)
    (isRepeat : Bool := false) : PaletteState × Option PaletteItem × Bool := Id.run do
  let kmods := maskKeyMods mods
  let shift := (kmods &&& 1) != 0
  let ctrl := (kmods &&& 2) != 0
  let alt := (kmods &&& 4) != 0
  let logo := (kmods &&& 8) != 0
  let primary := (ctrl || logo) && !alt
  let wordMod := (ctrl || alt) && !logo
  let lower := if 0x41 ≤ sym && sym ≤ 0x5a then sym + 0x20 else sym
  -- Toggle on Cmd/Ctrl+K (`0x6b`) or Cmd/Ctrl+Shift+F (`0x66`)
  if (primary && !shift && lower == 0x6b) || (primary && shift && lower == 0x66) then
    if isRepeat then return (st, none, st.isOpen)
    if st.isOpen then return (st.close, none, true)
    else return (st.openFresh, none, true)
  if !st.isOpen then return (st, none, false)
  if !st.preedit.isEmpty && (sym == 0xff1b || sym == 0xff08) then
    return ({ st with preedit := "" }, none, true)
  let count := filtered.size
  let clamped := if count == 0 then 0 else min st.selectedIdx (count - 1)
  match sym with
  | 0xff1b => return (st.close, none, true) -- Escape
  | 0xff0d | 0xff8d => -- Return / KP_Enter
    return (st.close, filtered[clamped]?, true)
  | 0xff52 | 0xff97 => -- Up
    let next := if count == 0 then 0 else (clamped + count - 1) % count
    return ({ st with selectedIdx := next }, none, true)
  | 0xff54 | 0xff99 => -- Down
    let next := if count == 0 then 0 else (clamped + 1) % count
    return ({ st with selectedIdx := next }, none, true)
  | 0xff50 => -- Home
    return ({ st with selectedIdx := 0 }, none, true)
  | 0xff57 => -- End
    return ({ st with selectedIdx := if count == 0 then 0 else count - 1 }, none, true)
  | 0xff51 | 0xff53 => -- Left / Right
    return ({ st with selectedAll := false }, none, true)
  | _ => pure ()
  if primary && !shift && lower == 0x61 then -- Cmd/Ctrl+A
    return ({ st with selectedAll := !st.query.isEmpty }, none, true)
  let isCtrlU := primary && !shift && lower == 0x75
  let isCtrlW := ctrl && !alt && !logo && !shift && lower == 0x77
  if sym == 0xff08 || (st.selectedAll && sym == 0xffff) || isCtrlU || isCtrlW then
    let nextQ :=
      if isCtrlU || st.selectedAll || (sym == 0xff08 && logo && !ctrl && !alt) then ""
      else if isCtrlW || (sym == 0xff08 && wordMod) then
        let cs := st.query.toList
        let arr := cs.toArray
        String.ofList (cs.take (prevWordGraphemePos arr arr.size))
      else
        let cs := st.query.toList
        let arr := cs.toArray
        String.ofList (cs.take (prevGraphemePos arr arr.size))
    return ({ st with query := nextQ, selectedIdx := 0, selectedAll := false }, none, true)
  return (st, none, true)

end PaletteState

/-- Proportional `SubPx` (`1/64` px) advance estimate per base scalar for `IBM Plex Sans 14px`
query tail-windowing inside `CommandPalette` (`W8-3`). -/
@[inline] def estimatePaletteCharSub (c : Char) : SubPx :=
  if c == 'i' || c == 'l' || c == 'I' || c == '1' || c == '!' || c == '.' ||
      c == ',' || c == ':' || c == ';' || c == '|' || c == '\'' || c == '`' || c == ' ' then
    256
  else if c == 'j' || c == 'f' || c == 't' || c == 'r' || c == '(' || c == ')' ||
      c == '[' || c == ']' || c == '{' || c == '}' || c == '-' then
    352
  else if c == 'W' || c == 'M' then
    864
  else if c == 'w' || c == 'm' || c == '@' || c == '%' then
    736
  else if c.toNat ≥ 0x1100 then
    1152
  else
    512

/-- Step backward across UAX #29 grapheme clusters from the end of `chars` while `used + adv ≤ budgetSub`
(admitting at least one cluster when `cur > 0` and `budgetSub > 0`). -/
def paletteTailBackAux (chars : Array Char) (cur used budgetSub : SubPx) (admitted : Bool) :
    Nat → Nat
  | 0 => cur
  | fuel + 1 =>
    if cur == 0 then 0
    else
      let prev := prevGraphemePos chars cur
      if prev ≥ cur then cur
      else
        let adv := estimatePaletteCharSub chars[prev]!
        if used + adv ≤ budgetSub || (!admitted && budgetSub > 0) then
          paletteTailBackAux chars prev (used + adv) budgetSub true fuel
        else
          cur

/-- Compute the UAX #29 grapheme-aligned tail start scalar `(tailStart, hasLeadingEllipsis)` so the
trailing query + CJK-safe preedit + `2px` caret (`+4px` slack) remain strictly inside `queryWSub` (`W8-3`). -/
def paletteVisibleTailStart (chars : Array Char) (queryWSub : SubPx) (preeditLen : Nat := 0) :
    Nat × Bool :=
  let n := chars.size
  if n == 0 then (0, false)
  else
    let caretAndPre : SubPx := pxToSub 6 + preeditLen * pxToSub 16
    let rawBudget : SubPx := if queryWSub > caretAndPre then queryWSub - caretAndPre else pxToSub 12
    let fullBudget : SubPx := max (pxToSub 12) ((rawBudget * 15) / 16)
    let s0 := paletteTailBackAux chars n 0 fullBudget false n
    if s0 == 0 then (0, false)
    else
      let ellW : SubPx := pxToSub 12
      let scrolledBudget : SubPx := if fullBudget > ellW then fullBudget - ellW else fullBudget / 2
      let s1 := paletteTailBackAux chars n 0 scrolledBudget false n
      (s1, s1 > 0)

/-- Build the `560px` Command Palette full-viewport scrim + modal card `WidgetNode`. -/
def buildCommandPaletteWidget (theme : LeanUI.Theme) (vpWidthPx vpHeightPx : Nat)
    (st : PaletteState) (filtered : Array PaletteItem) : WidgetNode :=
  let pal := theme.palette
  let vpW : SubPx := pxToSub (max 1 vpWidthPx)
  let vpH : SubPx := pxToSub (max 1 vpHeightPx)
  let cardW : SubPx := min (pxToSub 560) (if vpWidthPx > 48 then pxToSub (vpWidthPx - 48) else vpW)
  let innerW : SubPx := if cardW > pxToSub 16 then cardW - pxToSub 16 else cardW
  let topPad : SubPx := min (pxToSub 84) (vpH / 7)
  let availListPx : Nat := vpHeightPx - min vpHeightPx 210
  let maxVisible : Nat := max 1 (min 9 (availListPx / 44))
  let count := filtered.size
  let clampedSel : Nat := if count == 0 then 0 else min st.selectedIdx (count - 1)
  let scrollStart : Nat := if clampedSel >= maxVisible then clampedSel + 1 - maxVisible else 0
  let visibleItems := (filtered.toList.drop scrollStart).take maxVisible

  let small := captionText theme pal.textMuted
  let faintSmall : TextStyle := { small with color := pal.textFaint }
  let monoSmall : TextStyle := tabularMonoText theme 11 16 pal.textMuted
  let queryW : SubPx := if innerW > pxToSub 92 then innerW - pxToSub 92 else pxToSub 40
  let queryStyle : TextStyle := {
    (uiText theme (if st.query.isEmpty && st.preedit.isEmpty then pal.textMuted else pal.textPrimary)) with
    sizeSub := pxToSub 14, lineHeightSub := pxToSub 20
  }
  let caret : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0 |>.withFixedSize (pxToSub 2) (pxToSub 16))
      pal.accent (CornerRadii.uniform (pxToSub 1)) BorderStyle.none []
  let preeditStyle : TextStyle := { queryStyle with color := pal.accent, underline := true }
  let ellStyle : TextStyle := { queryStyle with color := pal.textMuted }
  let queryContent : List WidgetNode :=
    if st.query.isEmpty && st.preedit.isEmpty then
      [caret, measuredLabel (pxToSub 20) [unshapedRun queryStyle st.placeholder]]
    else if st.selectedAll && st.preedit.isEmpty then
      let pillInnerW := if queryW > pxToSub 8 then queryW - pxToSub 8 else queryW
      [WidgetNode.rrect
        (BoxStyle.row 0 |>.withAlign .center |>.withPadding (Edges.xy (pxToSub 3) 0))
        pal.accentMuted (CornerRadii.uniform (pxToSub 3)) BorderStyle.none
        [WidgetNode.text
          { (BoxStyle.row 0 |>.withFixedSize pillInnerW (pxToSub 20)) with clip := true }
          (pxToSub 20) [unshapedRun queryStyle st.query]]]
    else
      let qList := st.query.toList
      let qChars := qList.toArray
      let (tailStart, hasEll) :=
        if st.selectedAll || qChars.isEmpty then (0, false)
        else paletteVisibleTailStart qChars queryW st.preedit.length
      let visibleQuery := String.ofList (qList.drop tailStart)
      let ellRuns := if hasEll then [unshapedRun ellStyle "…"] else []
      let baseRuns := if visibleQuery.isEmpty || st.selectedAll then [] else [unshapedRun queryStyle visibleQuery]
      let preRuns := if st.preedit.isEmpty then [] else [unshapedRun preeditStyle st.preedit]
      [measuredLabel (pxToSub 20) (ellRuns ++ baseRuns ++ preRuns), caret]

  let queryBox : WidgetNode :=
    WidgetNode.box
      { (BoxStyle.row (pxToSub 2) |>.withAlign .center |>.withFixedSize queryW (pxToSub 24)) with clip := true }
      queryContent

  let escBadge : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0 |>.withAlign .center |>.withJustify .center |>.withFixedSize (pxToSub 34) (pxToSub 22))
      pal.surface (CornerRadii.uniform theme.radiusSm)
      (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
      [measuredLabel (pxToSub 16) [unshapedRun faintSmall "Esc"]]

  let searchBar : WidgetNode :=
    WidgetNode.box
      (BoxStyle.row (pxToSub 10)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 14) 0)
        |>.withFixedSize cardW (pxToSub 46))
      [icon "search" pal.textMuted 15, queryBox, escBadge]

  let divider : WidgetNode :=
    WidgetNode.box (BoxStyle.row 0 |>.withFixedSize cardW (pxToSub 1) |>.withBg pal.borderSubtle) []

  let rowH : SubPx := pxToSub 42
  let listNodes : List WidgetNode :=
    if visibleItems.isEmpty then
      let emptyMsg :=
        if st.query.isEmpty then "Type to search…"
        else s!"No matches for \"{st.query}\""
      [WidgetNode.box
        (BoxStyle.row 0 |>.withAlign .center |>.withJustify .center |>.withFixedSize innerW (pxToSub 68))
        [measuredLabel (pxToSub 18) [unshapedRun (uiText theme pal.textMuted) emptyMsg]]]
    else
      visibleItems.mapIdx fun i row =>
        let absIdx := scrollStart + i
        let isSelected := absIdx == clampedSel
        let rowBg : Color :=
          if isSelected then
            if theme.isDark then withAlpha pal.textPrimary 0x18
            else withAlpha pal.textStrong 0x0F
          else 0x00000000
        let hasShortcut := !row.shortcut.isEmpty
        let badgeW : SubPx := if hasShortcut then pxToSub 56 else if isSelected then pxToSub 22 else 0
        let textW : SubPx := if innerW > pxToSub 48 + badgeW then innerW - pxToSub 48 - badgeW else pxToSub 40
        let titleStyle : TextStyle :=
          uiText theme (if isSelected then pal.textStrong else pal.textPrimary) (if isSelected then 500 else 400)
        let titleNode : WidgetNode :=
          WidgetNode.text
            { (BoxStyle.row 0 |>.withFixedSize textW (pxToSub 18)) with clip := true }
            (pxToSub 18) [unshapedRun titleStyle row.title]
        let textChildren : List WidgetNode :=
          if row.subtitle.isEmpty then [titleNode]
          else
            let subNode : WidgetNode :=
              WidgetNode.text
                { (BoxStyle.row 0 |>.withFixedSize textW (pxToSub 15)) with clip := true }
                (pxToSub 15) [unshapedRun small row.subtitle]
            [titleNode, subNode]
        let textCol : WidgetNode :=
          WidgetNode.box
            (BoxStyle.col (pxToSub 1)
              |>.withJustify .center
              |>.withFixedSize textW (if row.subtitle.isEmpty then pxToSub 20 else pxToSub 34))
            textChildren
        let trailing : List WidgetNode :=
          if hasShortcut then
            [WidgetNode.rrect
              (BoxStyle.row 0
                |>.withAlign .center |>.withJustify .center
                |>.withPadding (Edges.xy (pxToSub 6) 0)
                |>.withFixedSize (pxToSub 48) (pxToSub 20))
              pal.surface (CornerRadii.uniform theme.radiusSm)
              (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
              [measuredLabel (pxToSub 16) [unshapedRun monoSmall row.shortcut]]]
          else if isSelected then
            [measuredLabel (pxToSub 16) [unshapedRun faintSmall "↵"]]
          else []
        let icColor := row.iconColor.getD (if isSelected then pal.textStrong else pal.textMuted)
        let hitId := paletteRowHitBase + absIdx
        WidgetNode.focusable hitId <|
          WidgetNode.rrect
            (BoxStyle.row (pxToSub 10)
              |>.withAlign .center
              |>.withPadding (Edges.xy (pxToSub 10) 0)
              |>.withFixedSize innerW rowH)
            rowBg (CornerRadii.uniform (pxToSub 7)) BorderStyle.none
            ([icon row.icon icColor 15, textCol] ++ trailing)
            (some hitId)

  let listContentH : SubPx :=
    if visibleItems.isEmpty then pxToSub 68
    else visibleItems.length * rowH + (visibleItems.length - 1) * pxToSub 2
  let listBox : WidgetNode :=
    WidgetNode.box
      (BoxStyle.col (pxToSub 2)
        |>.withPadding (Edges.xy (pxToSub 8) (pxToSub 6))
        |>.withFixedSize cardW (listContentH + pxToSub 12))
      listNodes

  let countLabel :=
    if count == 0 then "0 matches"
    else if count == 1 then "1 match"
    else s!"{count} matches"
  let footer : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0
        |>.withAlign .center
        |>.withJustify .spaceBetween
        |>.withPadding (Edges.xy (pxToSub 14) 0)
        |>.withFixedSize cardW (pxToSub 28))
      0x00000000 CornerRadii.zero
      { widths := Edges.trbl theme.borderWidth 0 0 0, color := pal.borderSubtle }
      [measuredLabel (pxToSub 16) [unshapedRun faintSmall "↑↓ Navigate   ↵ Open   Esc Close"],
       measuredLabel (pxToSub 16) [unshapedRun monoSmall countLabel]]

  let cardH : SubPx := pxToSub 46 + pxToSub 1 + listContentH + pxToSub 12 + pxToSub 28 + pxToSub 2
  let sh : ShadowStyle := {
    offsetX := 0, offsetY := Int.ofNat (pxToSub 12), blur := pxToSub 26, spread := 0, color := pal.shadowColor
  }
  let cardBg : Color := if theme.isDark then 0x1E1E1ED8 else 0xF6F6F4EE
  let card : WidgetNode :=
    WidgetNode.focusable paletteCardHitId <|
      WidgetNode.box
        (BoxStyle.col 0
          |>.withFixedSize cardW cardH
          |>.withBg cardBg
          |>.withRadius theme.radiusLg
          |>.withBorder theme.borderWidth pal.border
          |>.withShadow sh)
        [searchBar, divider, listBox, footer]
        (some paletteCardHitId)
  WidgetNode.box
    (BoxStyle.col 0
      |>.withAlign .center
      |>.withPadding (Edges.trbl topPad 0 0 0)
      |>.withFixedSize vpW vpH
      |>.withBg (if theme.isDark then 0x00000048 else 0x00000022))
    [card]

end LeanUI.Kit.CommandPalette
