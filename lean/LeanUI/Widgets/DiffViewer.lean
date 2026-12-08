import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.V2Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Widgets.CodeBlock
/-!
# LeanUI.Widgets.DiffViewer — Unified & Split Side-by-Side Diff Viewer (`0` FFI)

Pure declarative unified and split side-by-side diff viewer supporting:
- `DiffLineKind` (`context`, `add`, `del`, `hunkHeader`)
- `DiffMode` (`unified`, `split`)
- Dual line-number gutters (`oldLine`, `newLine`), semantic `diffAddBg`/`diffDelBg`/`diffHunkBg` styling,
  collapsible file header bar with `+additions` / `-deletions` badges, and focusable mode/collapse controls.
-/
namespace LeanUI.Widgets

/-- Classification of a single diff line. -/
inductive DiffLineKind where
  | context
  | add
  | del
  | hunkHeader
  deriving DecidableEq, Repr, Inhabited

/-- Presentation mode for a `DiffViewer`. -/
inductive DiffMode where
  | unified
  | split
  deriving DecidableEq, Repr, Inhabited

/-- A single annotated line in a unified diff hunk. -/
structure DiffLine where
  kind : DiffLineKind
  oldLine : Option Nat := none
  newLine : Option Nat := none
  text : String
  runs : List InlineRun := []
  deriving Repr, Inhabited

/-- A paired row in split (side-by-side) diff presentation. -/
structure SplitDiffRow where
  left : Option DiffLine
  right : Option DiffLine
  deriving Repr, Inhabited

/-- File-level diff state and metadata. -/
structure DiffFileSpec where
  filePath : String
  mode : DiffMode := .unified
  collapsed : Bool := false
  additions : Nat := 0
  deletions : Nat := 0
  collapseToggleId : Option WidgetId := none
  modeToggleId : Option WidgetId := none
  lines : List DiffLine := []
  startRow : Nat := 0
  maxVisibleRows : Option Nat := none
  focusedWidgetId : Option WidgetId := none
  syntaxLanguage : String := "lean"
  deriving Repr, Inhabited

/-- Deterministic fallback `InlineRun` synthesizer for diff line strings and line numbers. -/
@[inline] def diffSynthRun (style : TextStyle) (text : String) : InlineRun :=
  let charAdv : SubPx := max (6 * subPerPx) (style.sizeSub / 2)
  let glyphs : List ShapedGlyph :=
    text.toList.mapIdx fun idx c => {
      glyphId := c.toNat
      cluster := idx
      xAdvance := charAdv
    }
  { glyphs := glyphs, style := style, allowBreakAfter := false, hardBreakAfter := false, isSynthetic := true }

/-- Background fill color for a `DiffLineKind`. -/
@[inline] def diffLineBg (pal : Palette) : DiffLineKind → Color
  | .context    => pal.codeBg
  | .add        => pal.diffAddBg
  | .del        => pal.diffDelBg
  | .hunkHeader => pal.diffHunkBg

/-- Foreground text color for a `DiffLineKind`. -/
@[inline] def diffLineFg (pal : Palette) : DiffLineKind → Color
  | .context    => pal.textPrimary
  | .add        => pal.diffAddText
  | .del        => pal.diffDelText
  | .hunkHeader => pal.diffHunkText

/-- Prefix sigil (`" "`, `"+"`, `"-"`, `"@@"`) for a `DiffLineKind`. -/
@[inline] def diffLinePrefix : DiffLineKind → String
  | .context    => " "
  | .add        => "+"
  | .del        => "-"
  | .hunkHeader => "@@"

/-- Pair a list of unified `DiffLine`s into side-by-side `SplitDiffRow`s. -/
def pairSplitDiffLines : List DiffLine → List SplitDiffRow
  | [] => []
  | l1 :: l2 :: rest =>
    match l1.kind, l2.kind with
    | .del, .add =>
      { left := some l1, right := some l2 } :: pairSplitDiffLines rest
    | _, _ =>
      let row1 : SplitDiffRow :=
        match l1.kind with
        | .context => { left := some l1, right := some l1 }
        | .del => { left := some l1, right := none }
        | .add => { left := none, right := some l1 }
        | .hunkHeader => { left := some l1, right := some l1 }
      row1 :: pairSplitDiffLines (l2 :: rest)
  | [l] =>
    let row : SplitDiffRow :=
      match l.kind with
      | .context => { left := some l, right := some l }
      | .del => { left := some l, right := none }
      | .add => { left := none, right := some l }
      | .hunkHeader => { left := some l, right := some l }
    [row]

/-- Render a single unified diff row with old/new line-number gutters and colored background. -/
def buildUnifiedDiffRow (theme : Theme) (availW : SubPx) (line : DiffLine)
    (specLanguage : String := "lean") : WidgetNode :=
  let pal := theme.palette
  let rowH : SubPx := pxToSub 24
  let gutterW : SubPx := pxToSub 38
  let sigilW : SubPx := pxToSub 18
  let codeW : SubPx := availW - (2 * gutterW + sigilW + pxToSub 16)
  let bg := diffLineBg pal line.kind
  let fg := diffLineFg pal line.kind
  let gutterStyle : TextStyle := { (Theme.codeText theme) with sizeSub := theme.typo.xs, color := pal.textMuted }
  let codeStyle : TextStyle := { (Theme.codeText theme) with color := fg }
  let oldStr := match line.oldLine with | some n => toString n | none => ""
  let newStr := match line.newLine with | some n => toString n | none => ""
  let oldCell :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize gutterW (pxToSub 18))
      theme.typo.lineTight
      [diffSynthRun gutterStyle oldStr]
  let newCell :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize gutterW (pxToSub 18))
      theme.typo.lineTight
      [diffSynthRun gutterStyle newStr]
  let sigilCell :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize sigilW (pxToSub 18))
      theme.typo.lineTight
      [diffSynthRun codeStyle (diffLinePrefix line.kind)]
  let effectiveRuns :=
    if line.runs.isEmpty then
      let highlighted :=
        codeTokensToRuns theme (tokenizeSourceLine specLanguage line.text)
          |>.map (fun r => { r with style := { r.style with color := fg } })
      if highlighted.isEmpty then [diffSynthRun codeStyle line.text] else highlighted
    else line.runs
  let codeCell :=
    WidgetNode.text
      (BoxStyle.row 0 |>.withFixedSize codeW (pxToSub 18))
      theme.typo.lineTight
      effectiveRuns
  WidgetNode.box
    (BoxStyle.row (pxToSub 4)
      |>.withAlign .center
      |>.withPadding (Edges.xy (pxToSub 8) (pxToSub 3))
      |>.withFixedSize availW rowH
      |>.withBg bg)
    [oldCell, newCell, sigilCell, codeCell]

/-- Render one half (left or right pane) of a split diff row. -/
def buildSplitPaneCell (theme : Theme) (paneW : SubPx) (isLeft : Bool)
    (optLine : Option DiffLine) (specLanguage : String := "lean") : WidgetNode :=
  let pal := theme.palette
  let rowH : SubPx := pxToSub 24
  let gutterW : SubPx := pxToSub 34
  let codeW : SubPx := paneW - gutterW - pxToSub 14
  match optLine with
  | none =>
    WidgetNode.box
      (BoxStyle.row 0
        |>.withFixedSize paneW rowH
        |>.withBg pal.codeBg)
      []
  | some line =>
    let bg := diffLineBg pal line.kind
    let fg := diffLineFg pal line.kind
    let gutterStyle : TextStyle := { (Theme.codeText theme) with sizeSub := theme.typo.xs, color := pal.textMuted }
    let codeStyle : TextStyle := { (Theme.codeText theme) with color := fg }
    let lineNoStr :=
      match (if isLeft then line.oldLine else line.newLine) with
      | some n => toString n
      | none => ""
    let gutterCell :=
      WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize gutterW (pxToSub 18))
        theme.typo.lineTight
        [diffSynthRun gutterStyle lineNoStr]
    let effectiveRuns :=
      if line.runs.isEmpty then
        let sigil := diffLinePrefix line.kind ++ " "
        let highlighted :=
          codeTokensToRuns theme (tokenizeSourceLine specLanguage line.text)
            |>.map (fun r => { r with style := { r.style with color := fg } })
        if highlighted.isEmpty then [diffSynthRun codeStyle (sigil ++ line.text)]
        else diffSynthRun codeStyle sigil :: highlighted
      else line.runs
    let codeCell :=
      WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize codeW (pxToSub 18))
        theme.typo.lineTight
        effectiveRuns
    WidgetNode.box
      (BoxStyle.row (pxToSub 4)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 6) (pxToSub 3))
        |>.withFixedSize paneW rowH
        |>.withBg bg)
      [gutterCell, codeCell]

/-- Render a side-by-side `SplitDiffRow`. -/
def buildSplitDiffRow (theme : Theme) (availW : SubPx) (row : SplitDiffRow)
    (specLanguage : String := "lean") : WidgetNode :=
  let pal := theme.palette
  let rowH : SubPx := pxToSub 24
  let dividerW : SubPx := theme.borderWidth
  let paneW : SubPx := (availW - dividerW) / 2
  let leftPane := buildSplitPaneCell theme paneW true row.left specLanguage
  let divider :=
    WidgetNode.rrect
      (BoxStyle.col 0 |>.withFixedSize dividerW rowH)
      pal.borderSubtle
      CornerRadii.zero
  let rightPane := buildSplitPaneCell theme (availW - paneW - dividerW) false row.right specLanguage
  WidgetNode.box
    (BoxStyle.row 0 |>.withFixedSize availW rowH)
    [leftPane, divider, rightPane]

/-- Quiet `1px` `--focus-border`. `Kernel.focusBorder` paints no outer halo. -/
@[inline] def diffFocusBorderWidth : SubPx :=
  pxToSub LeanUI.V2.quietFocusChrome.borderWidth

/-- `true` when `wid` is the focused control. -/
@[inline] def diffControlFocused (focused wid : Option WidgetId) : Bool :=
  match focused, wid with
  | some f, some w => f == w
  | _, _ => false

/-- Border for a header control: quiet focus ring when focused, hairline otherwise. -/
def diffControlBorder (theme : Theme) (focused : Bool) : BorderStyle :=
  if focused then BorderStyle.uniform diffFocusBorderWidth theme.palette.focusRing
  else BorderStyle.uniform theme.borderWidth theme.palette.border

/-- Read `@@ -oldStart,oldLen +newStart,newLen @@` from a hunk header. Missing numbers are `0`. -/
private def parseHunkHeader (text : String) : Nat × Nat × Nat × Nat :=
  let dropAt (s : String) : String :=
    match s.splitOn "@" with
    | _ :: rest => String.join rest
    | [] => s
  let body := (dropAt text).replace "," " "
  let parts := (body.splitOn " ").filter (· != "")
  let numAt (i : Nat) : Nat :=
    match parts[i]? with
    | some p =>
      let digits := p.toList.dropWhile (fun c => c == '-' || c == '+')
      ((String.ofList digits).toNat?).getD 0
    | none => 0
  (numAt 0, numAt 2, numAt 1, numAt 3)

/-- One hunk: the header's ranges, or a synthesized span when a header is missing. -/
private def hunkFromLines (header : Option DiffLine) (body : List DiffLine) : LeanUI.V2.DiffHunk :=
  match header with
  | some h =>
    let (oldStart, newStart, oldLen, newLen) := parseHunkHeader h.text
    { oldStart, newStart, oldLen, newLen }
  | none =>
    let oldLen := body.foldl (fun n l => n + if l.kind == .add then 0 else 1) 0
    let newLen := body.foldl (fun n l => n + if l.kind == .del then 0 else 1) 0
    let oldStart := body.findSome? (·.oldLine) |>.getD 0
    let newStart := body.findSome? (·.newLine) |>.getD 0
    { oldStart, newStart, oldLen, newLen }

/-- Split unified lines into hunks. A missing header still yields one hunk. -/
def extractDiffHunks : List DiffLine → List LeanUI.V2.DiffHunk :=
  fun lines =>
    let rec go (accHeader : Option DiffLine) (accBody : List DiffLine)
        (rest : List DiffLine) (out : List LeanUI.V2.DiffHunk) : List LeanUI.V2.DiffHunk :=
      match rest with
      | [] =>
        match accHeader, accBody with
        | none, [] => out.reverse
        | _, _ => (hunkFromLines accHeader accBody.reverse :: out).reverse
      | l :: ls =>
        if l.kind == .hunkHeader then
          let out :=
            match accHeader, accBody with
            | none, [] => out
            | _, _ => hunkFromLines accHeader accBody.reverse :: out
          go (some l) [] ls out
        else
          go accHeader (l :: accBody) ls out
    go none [] lines []

/-- Lexicographic order on `(oldStart, newStart)`. -/
def diffHunkBefore (a b : LeanUI.V2.DiffHunk) : Bool :=
  a.oldStart < b.oldStart || (a.oldStart == b.oldStart && a.newStart <= b.newStart)

/-- Insertion into a list already ordered by `diffHunkBefore`. -/
private def insertDiffHunk (h : LeanUI.V2.DiffHunk) : List LeanUI.V2.DiffHunk → List LeanUI.V2.DiffHunk
  | [] => [h]
  | x :: xs =>
    if diffHunkBefore h x then h :: x :: xs else x :: insertDiffHunk h xs

/-- Order hunks lexicographically by `(oldStart, newStart)`. -/
def sortDiffHunks (hs : List LeanUI.V2.DiffHunk) : List LeanUI.V2.DiffHunk :=
  hs.foldl (fun acc h => insertDiffHunk h acc) []

/-- How many body rows the window may show. `none` shows the whole file. -/
def diffVisibleBudget (spec : DiffFileSpec) (rowCount : Nat) : Nat :=
  match spec.maxVisibleRows with
  | some n => n
  | none => if rowCount > 400 then 80 else rowCount

/-- Virtual window over body rows. Stays inside the row list via `clampLineSlice`. -/
def diffRowSlice (spec : DiffFileSpec) (rowCount : Nat) : LeanUI.V2.LineSlice :=
  LeanUI.V2.clampLineSlice rowCount spec.startRow (diffVisibleBudget spec rowCount)

/-- Spacer standing in for `rowCount` offscreen diff rows. -/
def buildDiffSpacer (availW rowH : SubPx) (rowCount : Nat) (bg : Color) : WidgetNode :=
  WidgetNode.box
    (BoxStyle.col 0 |>.withFixedSize availW (rowCount * rowH) |>.withBg bg)
    []

/-- Window a row list: top spacer, visible rows, bottom spacer. -/
def windowDiffRows (availW rowH : SubPx) (bg : Color) (slice : LeanUI.V2.LineSlice)
    (rows : List WidgetNode) : List WidgetNode :=
  let topCount := slice.startLine
  let bottomCount := slice.totalLines - slice.endLine
  let visible := (rows.drop slice.startLine).take (slice.endLine - slice.startLine)
  (if topCount = 0 then [] else [buildDiffSpacer availW rowH topCount bg])
    ++ visible
    ++ (if bottomCount = 0 then [] else [buildDiffSpacer availW rowH bottomCount bg])

/-- Build a complete `DiffViewer` widget (collapsible file header + unified or split diff body). -/
def buildDiffViewerWidget (theme : Theme) (availW : SubPx) (spec : DiffFileSpec) : WidgetNode :=
  let pal := theme.palette
  let headerH : SubPx := pxToSub 36
  let rowH : SubPx := pxToSub 24
  let fileLabelStyle : TextStyle := { (Theme.codeText theme) with weight := 600, color := pal.textPrimary }
  let addBadgeStyle : TextStyle := { (Theme.codeText theme) with sizeSub := theme.typo.xs, color := pal.diffAddText }
  let delBadgeStyle : TextStyle := { (Theme.codeText theme) with sizeSub := theme.typo.xs, color := pal.diffDelText }
  let modeLabelStyle : TextStyle := Theme.mutedText theme

  let collapseIcon := if spec.collapsed then "▸ " else "▾ "
  let collapseFocused := diffControlFocused spec.focusedWidgetId spec.collapseToggleId
  let fileTitleRaw : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0 |>.withFixedSize (availW - pxToSub 220) (pxToSub 22))
      (if collapseFocused then pal.surface else 0x00000000)
      CornerRadii.zero
      (if collapseFocused then diffControlBorder theme true else {})
      [WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize (availW - pxToSub 228) (pxToSub 20))
        theme.typo.lineBase
        [diffSynthRun fileLabelStyle (collapseIcon ++ spec.filePath)]]
      spec.collapseToggleId
  let fileTitle : WidgetNode :=
    match spec.collapseToggleId with
    | some wid => WidgetNode.focusable wid fileTitleRaw
    | none => fileTitleRaw

  let statsBadge : WidgetNode :=
    WidgetNode.box
      (BoxStyle.row (pxToSub 6) |>.withAlign .center |>.withFixedSize (pxToSub 92) (pxToSub 22))
      [ WidgetNode.rrect
          (BoxStyle.row 0 |>.withPadding (Edges.xy (pxToSub 6) (pxToSub 2)) |>.withFixedSize (pxToSub 42) (pxToSub 20))
          pal.diffAddBg
          (CornerRadii.uniform theme.radiusSm)
          (BorderStyle.uniform theme.borderWidth pal.success)
          [WidgetNode.text (BoxStyle.row 0 |>.withFixedSize (pxToSub 30) (pxToSub 16)) theme.typo.lineTight
            [diffSynthRun addBadgeStyle ("+" ++ toString spec.additions)]]
      , WidgetNode.rrect
          (BoxStyle.row 0 |>.withPadding (Edges.xy (pxToSub 6) (pxToSub 2)) |>.withFixedSize (pxToSub 42) (pxToSub 20))
          pal.diffDelBg
          (CornerRadii.uniform theme.radiusSm)
          (BorderStyle.uniform theme.borderWidth pal.danger)
          [WidgetNode.text (BoxStyle.row 0 |>.withFixedSize (pxToSub 30) (pxToSub 16)) theme.typo.lineTight
            [diffSynthRun delBadgeStyle ("-" ++ toString spec.deletions)]]
      ]

  let modeStr := match spec.mode with | .unified => "Unified" | .split => "Split"
  let modeFocused := diffControlFocused spec.focusedWidgetId spec.modeToggleId
  let modeBtnRaw : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 8) (pxToSub 3))
        |>.withFixedSize (pxToSub 68) (pxToSub 22))
      pal.surface
      (CornerRadii.uniform theme.radiusSm)
      (diffControlBorder theme modeFocused)
      [WidgetNode.text (BoxStyle.row 0 |>.withFixedSize (pxToSub 52) (pxToSub 16)) theme.typo.lineTight
        [diffSynthRun modeLabelStyle modeStr]]
      spec.modeToggleId
  let modeBtn : WidgetNode :=
    match spec.modeToggleId with
    | some wid => WidgetNode.focusable wid modeBtnRaw
    | none => modeBtnRaw

  let headerBar : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row (pxToSub 8)
        |>.withAlign .center
        |>.withJustify .spaceBetween
        |>.withPadding (Edges.xy (pxToSub 12) (pxToSub 7))
        |>.withFixedSize availW headerH)
      pal.elevatedSurface
      (if spec.collapsed then CornerRadii.uniform theme.radiusMd
       else { topLeft := theme.radiusMd, topRight := theme.radiusMd, bottomRight := 0, bottomLeft := 0 })
      (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
      [fileTitle, statsBadge, modeBtn]

  if spec.collapsed then
    headerBar
  else
    let allRows : List WidgetNode :=
      match spec.mode with
      | .unified => spec.lines.map (buildUnifiedDiffRow theme availW · spec.syntaxLanguage)
      | .split   => (pairSplitDiffLines spec.lines).map (buildSplitDiffRow theme availW · spec.syntaxLanguage)
    let slice := diffRowSlice spec allRows.length
    let bodyRows := windowDiffRows availW rowH pal.codeBg slice allRows
    let bodyH : SubPx := max rowH (allRows.length * rowH)
    let bodyContainer : WidgetNode :=
      WidgetNode.box
        (BoxStyle.col 0 |>.withFixedSize availW bodyH |>.withBg pal.codeBg)
        bodyRows
    WidgetNode.rrect
      (BoxStyle.col 0 |>.withFixedSize availW (headerH + bodyH))
      pal.codeBg
      (CornerRadii.uniform theme.radiusMd)
      (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
      [headerBar, bodyContainer]

end LeanUI.Widgets
