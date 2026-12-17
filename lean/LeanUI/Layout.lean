import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.Style
import LeanUI.V2Defs
/-!
# LeanUI.Layout — pure two-axis Flexbox, inline text run wrapping, scroll clipping, and `LayoutCache`
-/
namespace LeanUI

/-- One pre-shaped glyph or inline atom with advance and atlas/offset metadata in `SubPx`. -/
structure ShapedGlyph where
  glyphId : Nat
  cluster : Nat := 0
  xAdvance : SubPx
  yAdvance : Int := 0
  xOffset : Int := 0
  yOffset : Int := 0
  atlasSrc : Rect := { x := 0, y := 0, w := 0, h := 0 }
  atlasPage : Nat := 0
  sizePx : Nat × Nat := (0, 0)
  bearingPx : Int × Int := (0, 0)
  isColor : Bool := false
  isBreakOpportunity : Bool := false
  isHardBreak : Bool := false
  /-- Interior extended-grapheme-boundary scalar offsets strictly inside a multi-grapheme ligature
      (e.g. `[1]` for `"->"`), empty (`[]`) for atomic graphemes (`"e\u0301"`, `"👨‍👩‍👧‍👦"`). -/
  innerStops : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- A contiguous inline word/segment made of shaped glyphs. -/
structure InlineRun where
  /-- Scalar offset of a run in an editable text child. -/
  editorStart : Option Nat := none
  /-- True Unicode scalar length of the source segment (preserved across multi-char ligatures). -/
  scalarLen : Option Nat := none
  glyphs : List ShapedGlyph := []
  style : TextStyle := {}
  allowBreakAfter : Bool := true
  hardBreakAfter : Bool := false
  /-- True when `glyphs` hold placeholder Unicode codepoints (`Char.toNat`) awaiting HarfBuzz shaping. -/
  isSynthetic : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace InlineRun

@[inline] def advance (r : InlineRun) : SubPx :=
  r.glyphs.foldl (fun x g => x + g.xAdvance) 0

/-- True Unicode scalar count of `r` (`scalarLen` when recorded by shaper/editor, else `glyphs.length`). -/
@[inline] def effectiveScalarLen (r : InlineRun) : Nat :=
  r.scalarLen.getD r.glyphs.length

end InlineRun

/-- Structural glyph advance sum (`SubPx` / `Nat`). -/
def glyphsAdvanceSub : List ShapedGlyph → Nat
  | [] => 0
  | g :: gs => (g.xAdvance : Nat) + glyphsAdvanceSub gs

/-- Structural `InlineRun` list advance sum (`SubPx` / `Nat`). -/
def inlineRunsAdvanceSub : List InlineRun → Nat
  | [] => 0
  | r :: rs => glyphsAdvanceSub r.glyphs + inlineRunsAdvanceSub rs

/-- Accumulate glyphs from one overflowing run while `used + g.xAdvance + dotW ≤ maxW` (`W8-2`). -/
def clipGlyphsToEllipsisBudgetAux (dotW maxW used : Nat) (acc : List ShapedGlyph) :
    List ShapedGlyph → Nat × List ShapedGlyph
  | [] => (used, acc.reverse)
  | g :: gs =>
    if used + (g.xAdvance : Nat) + dotW > maxW then (used, acc.reverse)
    else clipGlyphsToEllipsisBudgetAux dotW maxW (used + (g.xAdvance : Nat)) (g :: acc) gs

/-- Walk all `InlineRun`s for single-line ellipsis truncation, keeping full prefix runs that fit
and truncating only the first overflowing run (never pushing a degenerate 0-glyph content run, `W8-2`). -/
def clipRunsToEllipsisBudgetAux (dotW maxW used : Nat) (acc : List InlineRun) :
    List InlineRun → List InlineRun
  | [] => acc.reverse
  | r :: rs =>
    let runW := glyphsAdvanceSub r.glyphs
    if used + runW + dotW ≤ maxW then
      clipRunsToEllipsisBudgetAux dotW maxW (used + runW) (r :: acc) rs
    else
      let (_, kept) := clipGlyphsToEllipsisBudgetAux dotW maxW used [] r.glyphs
      if !kept.isEmpty then
        acc.reverse ++ [{ r with glyphs := kept, allowBreakAfter := false, hardBreakAfter := false }]
      else
        match acc with
        | [] => []
        | prev :: rest =>
          rest.reverse ++ [{ prev with allowBreakAfter := false, hardBreakAfter := false }]

/-- Select the `TextStyle` of the run where ellipsis truncation occurs (`W8-2c` quorum hardening),
so `"…"` inherits the face/weight/color of the actually truncated run rather than the final run. -/
def ellipsisStyleForRunsAux (maxW used : Nat) (fallback : TextStyle) (runs : List InlineRun) : TextStyle :=
  match runs with
  | [] => fallback
  | r :: rs =>
    let runW := glyphsAdvanceSub r.glyphs
    if used + runW > maxW then r.style
    else ellipsisStyleForRunsAux maxW (used + runW) r.style rs

/-- Pure multi-run single-line ellipsis clipper (`W8-2` cure):
returns `runs` unchanged when `total ≤ maxWidth` or `runs.isEmpty`, returns `[]` when `dotW > maxWidth`
on an overflowing label, and otherwise retains every full prefix run that fits alongside `dots`
with total advance `≤ maxWidth` (`ShaperPasteNavSpec.clipInlineRunsEllipsisList_width_le_maxWidth`). -/
def clipInlineRunsEllipsisList (maxWidth : Nat) (runs dots : List InlineRun) : List InlineRun :=
  let total := inlineRunsAdvanceSub runs
  if total ≤ maxWidth || runs.isEmpty then runs
  else
    let dotW := inlineRunsAdvanceSub dots
    if dotW > maxWidth then []
    else
      let prefixRuns := clipRunsToEllipsisBudgetAux dotW maxWidth 0 [] runs
      let cleanDots := dots.map fun d => { d with allowBreakAfter := false, hardBreakAfter := false }
      prefixRuns ++ cleanDots

/-- Positioned glyph within a broken line (relative to the text block top-left in `SubPx`). -/
structure PositionedGlyph where
  glyph : ShapedGlyph
  relX : SubPx
  relY : SubPx
  color : Color
  deriving DecidableEq, Repr, Inhabited

/-- One wrapped line of positioned glyphs. -/
structure WrappedLine where
  hardBreakAfter : Bool := false
  glyphs : List PositionedGlyph := []
  widthSub : SubPx := 0
  heightSub : SubPx := 0
  ySub : SubPx := 0
  deriving DecidableEq, Repr, Inhabited

/-- Place glyphs left-to-right into a flat accumulator. Same order and end-x as the list fold. -/
def placeGlyphsInto (acc : Array PositionedGlyph) (curX ySub : SubPx) (color : Color) :
    List ShapedGlyph → Array PositionedGlyph × SubPx
  | [] => (acc, curX)
  | g :: gs =>
    let pg : PositionedGlyph := { glyph := g, relX := curX, relY := ySub, color := color }
    placeGlyphsInto (acc.push pg) (curX + g.xAdvance) ySub color gs

/-- Place a list of glyphs left-to-right starting at `(curX, ySub)`. -/
def placeGlyphs (curX ySub : SubPx) (color : Color) (gs : List ShapedGlyph) :
    List PositionedGlyph × SubPx :=
  let (acc, endX) := placeGlyphsInto #[] curX ySub color gs
  (acc.toList, endX)

/-- One completed line still stored as a flat glyph array. -/
structure WrapAcc where
  glyphs : Array PositionedGlyph := #[]
  widthSub : SubPx := 0
  heightSub : SubPx := 0
  ySub : SubPx := 0
  hardBreakAfter : Bool := false

/-- Group consecutive `ShapedGlyph`s sharing an identical `cluster` into indivisible grapheme chunks
    (structural recursion on `List ShapedGlyph` so emergency wrapping never splits a grapheme). -/
def groupClusterChunksAux (curCluster : Nat) (curRev : List ShapedGlyph) :
    List ShapedGlyph → List (List ShapedGlyph)
  | [] => if curRev.isEmpty then [] else [curRev.reverse]
  | g :: gs =>
    if g.cluster == curCluster then
      groupClusterChunksAux curCluster (g :: curRev) gs
    else
      curRev.reverse :: groupClusterChunksAux g.cluster [g] gs

def groupClusterChunks : List ShapedGlyph → List (List ShapedGlyph)
  | [] => []
  | g :: gs => groupClusterChunksAux g.cluster [g] gs

@[inline] def glyphListAdvance (gs : List ShapedGlyph) : SubPx :=
  gs.foldl (fun x g => x + g.xAdvance) 0

/-- Emergency grapheme-safe line breaker for a single run starting at `x = 0` whose advance exceeds
    `maxWidthSub > 0`: packs whole `cluster` chunks onto `maxWidthSub`-bounded lines while always
    advancing by at least one grapheme chunk per line (even if a single grapheme exceeds `maxWidthSub`). -/
def placeOversizedChunks (maxWidthSub runH : SubPx) (curY : SubPx) (color : Color)
    (hardBreakAfter : Bool) (acc : Array WrapAcc) (curGlyphs : Array PositionedGlyph)
    (curX : SubPx) : List (List ShapedGlyph) →
    Array PositionedGlyph × SubPx × SubPx × SubPx × Array WrapAcc
  | [] =>
    if hardBreakAfter then
      let acc' := acc.push {
        hardBreakAfter := true
        glyphs := curGlyphs
        widthSub := curX
        heightSub := runH
        ySub := curY
      }
      (#[], 0, 0, curY + runH, acc')
    else
      (curGlyphs, curX, runH, curY, acc)
  | chunk :: rest =>
    let cAdv := glyphListAdvance chunk
    if curX > 0 && curX + cAdv > maxWidthSub then
      let acc' := acc.push {
        glyphs := curGlyphs
        widthSub := curX
        heightSub := runH
        ySub := curY
      }
      let nextY := curY + runH
      let (placed, nextX) := placeGlyphsInto #[] 0 nextY color chunk
      placeOversizedChunks maxWidthSub runH nextY color hardBreakAfter acc' placed nextX rest
    else
      let (merged, nextX) := placeGlyphsInto curGlyphs curX curY color chunk
      placeOversizedChunks maxWidthSub runH curY color hardBreakAfter acc merged nextX rest

/-- Tail-recursive wrap. Uses word/run boundaries first; falls back to grapheme-safe emergency breaks
    when a single run starting at `x = 0` exceeds `maxWidthSub > 0`. -/
def wrapInlineRunsGo (maxWidthSub defaultLineHeight : SubPx)
    (curGlyphs : Array PositionedGlyph) (curX curLineH curY : SubPx)
    (acc : Array WrapAcc) (runs : List InlineRun) : Array WrapAcc :=
  match runs with
  | [] =>
    if curGlyphs.isEmpty then acc
    else
      acc.push {
        glyphs := curGlyphs
        widthSub := curX
        heightSub := max curLineH defaultLineHeight
        ySub := curY
      }
  | r :: rs =>
    let runAdv := r.advance
    let runH := max r.style.lineHeightSub defaultLineHeight
    let wraps := maxWidthSub > 0 && curX > 0 && curX + runAdv > maxWidthSub
    if wraps then
      let completedH := max curLineH defaultLineHeight
      let nextY := curY + completedH
      let acc' := acc.push {
        glyphs := curGlyphs
        widthSub := curX
        heightSub := completedH
        ySub := curY
      }
      if maxWidthSub > 0 && runAdv > maxWidthSub then
        let (remG, remX, remH, remY, acc'') :=
          placeOversizedChunks maxWidthSub runH nextY r.style.color r.hardBreakAfter acc' #[] 0
            (groupClusterChunks r.glyphs)
        wrapInlineRunsGo maxWidthSub defaultLineHeight remG remX remH remY acc'' rs
      else
        let (placed, nextX) := placeGlyphsInto #[] 0 nextY r.style.color r.glyphs
        if r.hardBreakAfter then
          let acc'' := acc'.push {
            hardBreakAfter := true
            glyphs := placed
            widthSub := nextX
            heightSub := runH
            ySub := nextY
          }
          wrapInlineRunsGo maxWidthSub defaultLineHeight #[] 0 0 (nextY + runH) acc'' rs
        else
          wrapInlineRunsGo maxWidthSub defaultLineHeight placed nextX runH nextY acc' rs
    else if maxWidthSub > 0 && curX == 0 && runAdv > maxWidthSub then
      let (remG, remX, remH, remY, acc') :=
        placeOversizedChunks maxWidthSub runH curY r.style.color r.hardBreakAfter acc curGlyphs 0
          (groupClusterChunks r.glyphs)
      wrapInlineRunsGo maxWidthSub defaultLineHeight remG remX remH remY acc' rs
    else
      let lineH' := max curLineH runH
      let (merged, nextX) := placeGlyphsInto curGlyphs curX curY r.style.color r.glyphs
      if r.hardBreakAfter then
        let acc' := acc.push {
          hardBreakAfter := true
          glyphs := merged
          widthSub := nextX
          heightSub := lineH'
          ySub := curY
        }
        wrapInlineRunsGo maxWidthSub defaultLineHeight #[] 0 0 (curY + lineH') acc' rs
      else
        wrapInlineRunsGo maxWidthSub defaultLineHeight merged nextX lineH' curY acc rs

/-- Wrap a sequence of `InlineRun`s into lines of width at most `maxWidthSub` (when `maxWidthSub > 0`). -/
def wrapInlineRunsAux (maxWidthSub defaultLineHeight : SubPx)
    (curGlyphs : List PositionedGlyph) (curX curLineH curY : SubPx)
    (runs : List InlineRun) : List WrappedLine :=
  let acc := wrapInlineRunsGo maxWidthSub defaultLineHeight curGlyphs.toArray curX curLineH curY #[] runs
  acc.toList.map fun w => {
    hardBreakAfter := w.hardBreakAfter
    glyphs := w.glyphs.toList
    widthSub := w.widthSub
    heightSub := w.heightSub
    ySub := w.ySub
  }

/-- Wrap inline runs into top-to-bottom `WrappedLine`s and compute bounding `(widthSub, heightSub)`. -/
def wrapInlineRuns (maxWidthSub defaultLineHeight : SubPx) (runs : List InlineRun) :
    List WrappedLine × SubPx × SubPx :=
  let lines := wrapInlineRunsAux maxWidthSub defaultLineHeight [] 0 0 0 runs
  let maxW := lines.foldl (fun acc l => max acc l.widthSub) 0
  let totalH := match lines.getLast? with
    | none => 0
    | some last => last.ySub + last.heightSub
  (lines, maxW, totalH)

/-- Insertion stops of a displayed editor row, in logical scalar and pixel coordinates. -/
structure EditorRow where
  start : Nat
  stops : List (Nat × SubPx)
  top : SubPx
  height : SubPx
  /-- Total visual width (`line.widthSub`) of the displayed line, used for full-glyph soft-wrap selections. -/
  widthSub : SubPx := 0
  deriving Inhabited

@[inline] def EditorRow.endX (r : EditorRow) : SubPx :=
  r.widthSub

/-- Build visual insertion stops for one `WrappedLine`:
    1. Coalesces consecutive positioned glyphs sharing an identical `cluster` (e.g. base + combining mark
       or ZWJ sequence), keeping the leading glyph's `relX` and summing the cluster's total visual width.
    2. Subdivides ONLY explicit multi-grapheme ligatures (`innerStops` non-empty, e.g. `"->"`) across the
       cluster's visual width, never splitting single-grapheme multi-scalar clusters (`"e\u0301"`,
       `"👨‍👩‍👧‍👦"`) and never interpolating across RTL/LTR cluster jumps.
    3. Deduplicates scalar offsets so every visual stop in `EditorRow.stops` has a unique logical scalar ID. -/
def expandLineStops (glyphs : List PositionedGlyph) (ends : List (Nat × SubPx)) :
    List (Nat × SubPx) := Id.run do
  let mut groups : Array (Nat × SubPx × SubPx × List Nat) := #[]
  for pg in glyphs do
    let c := pg.glyph.cluster
    let adv := pg.glyph.xAdvance
    match groups.back? with
    | some (prevC, prevX, prevAdv, prevInner) =>
      if prevC == c then
        groups := groups.pop.push (prevC, prevX, prevAdv + adv, prevInner)
      else
        groups := groups.push (c, pg.relX, adv, pg.glyph.innerStops)
    | none =>
      groups := groups.push (c, pg.relX, adv, pg.glyph.innerStops)
  let mut raw : Array (Nat × SubPx) := #[]
  for (c0, x0, advSum, inner) in groups.toList do
    raw := raw.push (c0, x0)
    if !inner.isEmpty then
      let m := inner.length + 1
      let mut idx := 1
      for s in inner do
        raw := raw.push (s, x0 + (advSum * idx) / m)
        idx := idx + 1
  for e in ends do
    raw := raw.push e
  let mut out : Array (Nat × SubPx) := #[]
  for p in raw.toList do
    if !out.toList.any (fun q => q.1 == p.1) then
      out := out.push p
  return out.toList

/-- Resolve empty lines and soft-wrap boundaries against the displayed glyph clusters.
A shared boundary belongs to the start of the following wrapped row. -/
def editorRows (lines : List WrappedLine) (length : Nat) : List EditorRow := Id.run do
  let mut rows := []
  let mut next := length
  for line in lines.reverse do
    let last := rows.isEmpty
    let stop := next - (if !last && line.hardBreakAfter then 1 else 0)
    let ends := if last || line.hardBreakAfter then [(stop, line.widthSub)] else []
    let expanded := expandLineStops line.glyphs ends
    let stops := if last || line.hardBreakAfter then expanded else expanded.filter (·.1 != stop)
    let first := stops.foldl (fun n p => min n p.1) stop
    rows := {
      start := first, stops,
      top := line.ySub, height := line.heightSub, widthSub := line.widthSub
    } :: rows
    next := first
  return rows

/-- Resolve the displayed `EditorRow` index owning logical scalar `caret`:
    matches an exact visual stop `p.1 == caret` first (preserving row ownership across emergency-wrapped
    RTL runs where `row.start` is descending), falling back to ascending `row.start ≤ caret`. -/
def editorRowIndex (rows : List EditorRow) (caret : Nat) : Nat :=
  match rows.findIdx? (fun r => r.stops.any (fun p => p.1 == caret)) with
  | some idx => idx
  | none => (rows.takeWhile (·.start ≤ caret)).length - 1

/-- Hit-test a content-relative X coordinate (`relXSub` in `SubPx`) against one `EditorRow`,
    returning the scalar offset of the closest visual insertion stop (`ClusterCaretSpec.clickXToPos`). -/
def hitTestEditorRowX (row : EditorRow) (relXSub : Int) : Nat :=
  let target : Nat := (max 0 relXSub).toNat
  let dist (a b : Nat) : Nat := max a b - min a b
  match row.stops with
  | [] => row.start
  | hd :: tl =>
    (tl.foldl (fun best p => if dist p.2 target < dist best.2 target then p else best) hd).1

/-- Resolve a visual row before choosing a glyph or an insertion stop. -/
def editorRowAtY? (rows : List EditorRow) (y : Int) : Option EditorRow :=
  (rows.find? fun row => y < Int.ofNat (row.top + max 1 row.height)).orElse fun _ => rows.getLast?

def hitTestEditorRows (rows : List EditorRow) (relXSub relYSub : Int) : Nat :=
  match editorRowAtY? rows relYSub with
  | none => 0
  | some row => hitTestEditorRowX row relXSub

/-- Resolve the visual `SubPx` X coordinate of scalar `pos` on `row`:
    matches an exact stop `p.1 == pos` first (preserving non-monotone RTL/bidi visual stops such as
    `(scalar 0, xSub 2312)` in `"مرحبا hello"` so click-to-caret and painted caret round-trip),
    falling back to the first stop `p.1 > pos`, or the trailing row stop. -/
def resolveRowCaretX (row : EditorRow) (pos : Nat) : SubPx :=
  match row.stops.find? (fun p => p.1 == pos) with
  | some (_, x) => x
  | none =>
    match row.stops.find? (fun p => p.1 > pos) with
    | some (_, x) => x
    | none =>
      match row.stops.getLast? with
      | some (_, x) => x
      | none => 0

def maxEditorStopScalar (rows : List EditorRow) (init : Nat) : Nat :=
  rows.foldl (fun m r => r.stops.foldl (fun k p => max k p.1) m) init

def selectionRectsForRowsGo (selMin selMax tailMax : Nat) : List EditorRow → List Rect
  | [] => []
  | row :: rest =>
    let hasNext := !rest.isEmpty
    let rowEnd : Nat := match rest with
      | nxt :: _ => nxt.start
      | [] => max row.start tailMax
    let restRects := selectionRectsForRowsGo selMin selMax tailMax rest
    if selMax > row.start && selMin < max (row.start + 1) rowEnd then
      let xFor (pos : Nat) : SubPx := resolveRowCaretX row pos
      let x0 := xFor (max selMin row.start)
      let rowRight := max row.endX row.widthSub
      let x1 :=
        if selMax ≥ rowEnd && hasNext then
          let endStopX := match row.stops.getLast? with | some (_, x) => x | none => x0
          max (x0 + pxToSub 4) (max rowRight endStopX)
        else
          xFor selMax
      let w := max (pxToSub 2) (max x0 x1 - min x0 x1)
      { x := Int.ofNat (min x0 x1)
        y := Int.ofNat row.top
        w := Int.ofNat w
        h := Int.ofNat (max (pxToSub 2) row.height) } :: restRects
    else
      restRects

/-- Compute content-relative `SubPx` selection highlight rectangles across `rows` for scalar
    range `[selMin, selMax)` (`selMin < selMax`) in single-pass `O(rows)` structural recursion. -/
def selectionRectsForRows (rows : List EditorRow) (selMin selMax : Nat) : List Rect :=
  if selMin ≥ selMax then []
  else
    match rows with
    | [] => []
    | first :: _ => selectionRectsForRowsGo selMin selMax (maxEditorStopScalar rows first.start) rows

/-- Scroll state for a 2D or vertical scroll container in `SubPx`. -/
structure ScrollSpec where
  offsetX : SubPx := 0
  offsetY : SubPx := 0
  contentWidth : SubPx := 0
  contentHeight : SubPx := 0
  /-- Scalar caret and displayed text length, when following an editor insertion point. -/
  revealCaret : Option (Nat × Nat) := none
  /-- Whether to paint the overlay scrollbar thumb when content overflows. -/
  showScrollbar : Bool := true
  /-- Thumb opacity (`0..255`) applied on top of the theme tint; auto-hide hosts fade it. -/
  scrollbarOpacity : Nat := 255
  deriving DecidableEq, Repr, Inhabited

namespace ScrollSpec

/-- Clamp and step vertical scroll offset using `Kernel.scrollStep` and `Kernel.scrollLimit`. -/
@[inline] def stepY (s : ScrollSpec) (viewportH : SubPx) (deltaY : Int) : ScrollSpec :=
  let limit := scrollLimit s.contentHeight viewportH
  let nextY := min limit (scrollStep s.contentHeight viewportH s.offsetY deltaY)
  { s with offsetY := nextY }

/-- Clamp and step horizontal scroll offset using `Kernel.scrollStep` and `Kernel.scrollLimit`. -/
@[inline] def stepX (s : ScrollSpec) (viewportW : SubPx) (deltaX : Int) : ScrollSpec :=
  let limit := scrollLimit s.contentWidth viewportW
  let nextX := min limit (scrollStep s.contentWidth viewportW s.offsetX deltaX)
  { s with offsetX := nextX }

end ScrollSpec

/-- Declarative input node to the two-axis Flexbox and inline layout engine. -/
inductive LayoutNode where
  | box (id : Option EntityId) (style : BoxStyle) (children : List LayoutNode)
  | text (id : Option EntityId) (style : BoxStyle) (lineHeightSub : SubPx) (runs : List InlineRun)
  | scroll (id : Option EntityId) (style : BoxStyle) (scroll : ScrollSpec) (child : LayoutNode)
  deriving Repr, Inhabited

/-- Computed layout box for a node, preserving both logical `SubPx` (`rectSub`) and device-pixel `rectDev`. -/
inductive ComputedBox where
  | mk
    (id : Option EntityId)
    (style : BoxStyle)
    (rectSub : Rect)
    (contentRectSub : Rect)
    (rectDev : Rect)
    (contentRectDev : Rect)
    (damageRectDev : Rect)
    (lines : List WrappedLine)
    (scrollOffset : Option (SubPx × SubPx))
    (scrollLimitXY : Option (SubPx × SubPx))
    (focusedBorderPrim : Option Prim)
    (children : List ComputedBox)
  deriving Repr, Inhabited

namespace ComputedBox

@[inline] def id : ComputedBox → Option EntityId
  | .mk v _ _ _ _ _ _ _ _ _ _ _ => v

@[inline] def style : ComputedBox → BoxStyle
  | .mk _ v _ _ _ _ _ _ _ _ _ _ => v

@[inline] def rectSub : ComputedBox → Rect
  | .mk _ _ v _ _ _ _ _ _ _ _ _ => v

@[inline] def contentRectSub : ComputedBox → Rect
  | .mk _ _ _ v _ _ _ _ _ _ _ _ => v

@[inline] def rectDev : ComputedBox → Rect
  | .mk _ _ _ _ v _ _ _ _ _ _ _ => v

@[inline] def contentRectDev : ComputedBox → Rect
  | .mk _ _ _ _ _ v _ _ _ _ _ _ => v

@[inline] def damageRectDev : ComputedBox → Rect
  | .mk _ _ _ _ _ _ v _ _ _ _ _ => v

@[inline] def lines : ComputedBox → List WrappedLine
  | .mk _ _ _ _ _ _ _ v _ _ _ _ => v

@[inline] def scrollOffset : ComputedBox → Option (SubPx × SubPx)
  | .mk _ _ _ _ _ _ _ _ v _ _ _ => v

@[inline] def scrollLimitXY : ComputedBox → Option (SubPx × SubPx)
  | .mk _ _ _ _ _ _ _ _ _ v _ _ => v

@[inline] def focusedBorderPrim : ComputedBox → Option Prim
  | .mk _ _ _ _ _ _ _ _ _ _ v _ => v

@[inline] def children : ComputedBox → List ComputedBox
  | .mk _ _ _ _ _ _ _ _ _ _ _ v => v

end ComputedBox

namespace LayoutNode

@[inline] def styleOf : LayoutNode → BoxStyle
  | .box _ s _ => s
  | .text _ s _ _ => s
  | .scroll _ s _ _ => s

@[inline] def idOf : LayoutNode → Option EntityId
  | .box id _ _ => id
  | .text id _ _ _ => id
  | .scroll id _ _ _ => id

end LayoutNode

/-- Intrinsic content measurement `(widthSub, heightSub)` (including padding & margins) for a `LayoutNode`. -/
def measureNode (availWidthSub : SubPx) : LayoutNode → SubPx × SubPx
  | .box _ s children =>
    if s.minWidth == s.maxWidth && s.minHeight == s.maxHeight then
      (s.minWidth + s.margin.horizontal, s.minHeight + s.margin.vertical)
    else
    let padW := s.padding.horizontal
    let padH := s.padding.vertical
    let marW := s.margin.horizontal
    let marH := s.margin.vertical
    let innerAvailW := availWidthSub - (padW + marW)
    let childMeasures : List (SubPx × SubPx) := measureNodeList innerAvailW children
    let count := childMeasures.length
    let totalGap := if count > 1 then s.gap * (count - 1) else 0
    let (contentW, contentH) :=
      match s.axis with
      | .row =>
        let sumW := (childMeasures.map Prod.fst).sum + totalGap
        let maxH := childMeasures.foldl (fun acc (p : SubPx × SubPx) => max acc p.2) 0
        (sumW, maxH)
      | .column =>
        let maxW := childMeasures.foldl (fun acc (p : SubPx × SubPx) => max acc p.1) 0
        let sumH := (childMeasures.map Prod.snd).sum + totalGap
        (maxW, sumH)
    let rawW := max s.basis (contentW + padW)
    let rawH := max (if s.axis == Axis.column then s.basis else 0) (contentH + padH)
    let clampedW := clampNat s.minWidth s.maxWidth rawW
    let clampedH := clampNat s.minHeight s.maxHeight rawH
    (clampedW + marW, clampedH + marH)
  | .text _ s lineHeightSub runs =>
    if s.minWidth == s.maxWidth && s.minHeight == s.maxHeight then
      (s.minWidth + s.margin.horizontal, s.minHeight + s.margin.vertical)
    else
    let padW := s.padding.horizontal
    let padH := s.padding.vertical
    let marW := s.margin.horizontal
    let marH := s.margin.vertical
    let innerAvailW := availWidthSub - (padW + marW)
    -- A single run that fits within `innerAvailW` (or when unconstrained) needs no glyph placement;
    -- an oversized single run (e.g. a 200-char unbroken URL) wraps via `wrapInlineRuns`.
    let (textW, textH) := match runs with
      | [r] =>
        let rAdv := r.advance
        if innerAvailW == 0 || rAdv ≤ innerAvailW then
          (rAdv, if r.glyphs.isEmpty && !r.hardBreakAfter then 0 else max r.style.lineHeightSub lineHeightSub)
        else
          let (_, w, h) := wrapInlineRuns innerAvailW lineHeightSub runs; (w, h)
      | _ => let (_, w, h) := wrapInlineRuns innerAvailW lineHeightSub runs; (w, h)
    let rawW := max s.basis (textW + padW)
    let rawH := max (textH + padH) s.minHeight
    let clampedW := clampNat s.minWidth s.maxWidth rawW
    let clampedH := clampNat s.minHeight s.maxHeight rawH
    (clampedW + marW, clampedH + marH)
  | .scroll _ s _ child =>
    if s.minWidth == s.maxWidth && s.minHeight == s.maxHeight then
      (s.minWidth + s.margin.horizontal, s.minHeight + s.margin.vertical)
    else
    let padW := s.padding.horizontal
    let padH := s.padding.vertical
    let marW := s.margin.horizontal
    let marH := s.margin.vertical
    let viewportW := clampNat s.minWidth s.maxWidth (availWidthSub - marW)
    let (cw, ch) := measureNode (viewportW - padW) child
    let rawW := max s.basis (cw + padW)
    let rawH := max (if s.axis == Axis.column then s.basis else 0) (ch + padH)
    let clampedW := clampNat s.minWidth s.maxWidth rawW
    let clampedH := clampNat s.minHeight s.maxHeight rawH
    (clampedW + marW, clampedH + marH)
where
  measureNodeList (availW : SubPx) : List LayoutNode → List (SubPx × SubPx)
    | [] => []
    | n :: ns => measureNode availW n :: measureNodeList availW ns

/-- Build a `FlexItem` along `axis` from a child node and its intrinsic `(measuredW, measuredH)`. -/
def toFlexItem (axis : Axis) (s : BoxStyle) (measuredW measuredH : SubPx) : FlexItem :=
  match axis with
  | .row =>
    let marW := s.margin.horizontal
    let base := clampNat s.minWidth s.maxWidth (max s.basis (measuredW - marW)) + marW
    { basis := base,
      grow := s.grow,
      minMain := s.minWidth + marW,
      maxMain := s.maxWidth + marW }
  | .column =>
    let marH := s.margin.vertical
    let base := clampNat s.minHeight s.maxHeight (max s.basis (measuredH - marH)) + marH
    { basis := base,
      grow := s.grow,
      minMain := s.minHeight + marH,
      maxMain := s.maxHeight + marH }

/-- Open `maxMain` used when a child does not name a tight cap (`BoxStyle` default). -/
def openMaxMain : Nat := 1048576 * subPerPx + 1048576 * subPerPx

/-- Flat flex arena: children of each node are the contiguous span `[childBegin, childEnd)`. -/
structure FlexArena where
  nodes : Array LeanUI.V2.ArenaFlexNode := #[]
  deriving Inhabited

namespace FlexArena

/-- `ArenaValid`: every stored span is inside the array. -/
def valid (a : FlexArena) : Prop :=
  LeanUI.V2.ArenaValid a.nodes

/-- Push one childless item. The new node is a valid empty span at the end. -/
def pushLeaf (a : FlexArena) (item : FlexItem) : FlexArena :=
  { a with nodes := a.nodes.push { item := item, childBegin := a.nodes.size, childEnd := a.nodes.size } }

/-- Allocate `kids` as one contiguous span, then the parent that owns that span.
`childBegin ≤ childEnd ≤ nodes.size` holds by construction. -/
def pushSpan (a : FlexArena) (item : FlexItem) (kids : Array FlexItem) : FlexArena :=
  let begin := a.nodes.size
  let withKids := kids.foldl (fun arr k => arr.push {
    item := k, childBegin := begin + kids.size, childEnd := begin + kids.size
  }) a.nodes
  { nodes := withKids.push { item := item, childBegin := begin, childEnd := begin + kids.size } }

end FlexArena

/-- Main sizes of a node's children. Uses the clamped arena kernel when any child
has a tight `maxMain`; otherwise the unclamped arena kernel. `none` if the span
is not inside the arena. -/
def arenaMainSizes (avail : Nat) (arena : FlexArena) (n : LeanUI.V2.ArenaFlexNode) : Option (List Nat) :=
  if n.childBegin ≤ n.childEnd ∧ n.childEnd ≤ arena.nodes.size then
    let slice := LeanUI.V2.arenaSlice arena.nodes n.childBegin n.childEnd
    let tight := slice.any fun it => it.maxMain < openMaxMain
    if tight then LeanUI.V2.arenaFlexMainClamped avail arena.nodes n
    else LeanUI.V2.arenaFlexMain avail arena.nodes n
  else
    none

/-- Build a one-level arena whose parent span is exactly `items`, in order. -/
def flexItemsArena (items : List FlexItem) : FlexArena × LeanUI.V2.ArenaFlexNode :=
  let kids := items.toArray
  let arena := FlexArena.pushSpan {} { basis := 0, grow := 0, maxMain := openMaxMain } kids
  let last := arena.nodes.size - 1
  if h : last < arena.nodes.size then
    (arena, arena.nodes[last])
  else
    (arena, { item := { basis := 0, grow := 0, maxMain := openMaxMain }, childBegin := 0, childEnd := 0 })

/-- Arena-backed main-axis sizes. Agrees with `flexMain` / `flexMainClamped` on the same items. -/
def layoutFlexChildren (avail : Nat) (items : List FlexItem) : List Nat :=
  let (arena, parent) := flexItemsArena items
  match arenaMainSizes avail arena parent with
  | some sizes => sizes
  | none =>
    if items.any fun it => it.maxMain < openMaxMain then flexMainClamped avail items
    else flexMain avail items

/-- Solve main-axis child sizes. Overflow still shrinks; growth goes through the flat arena. -/
def solveFlexMain (axis : Axis) (availMain : SubPx) (children : List LayoutNode)
    (measures : List (SubPx × SubPx)) : List SubPx :=
  let items := (children.zip measures).map fun (c, (mw, mh)) =>
    toFlexItem axis c.styleOf mw mh
  let basesSum := (items.map (·.basis)).sum
  if basesSum ≤ availMain then
    layoutFlexChildren availMain items
  else
    let weights := children.map fun c => c.styleOf.shrink
    if weights.sum > 0 then
      flexShrink availMain items weights
    else
      layoutFlexChildren availMain items

/-- Compute main-axis starting offset and inter-item spacing for `Justify`. -/
def computeJustifyOffsets (justify : Justify) (availMain usedMain baseGap count : SubPx) : SubPx × SubPx :=
  let totalBaseGap := if count > 1 then baseGap * (count - 1) else 0
  let occupied := usedMain + totalBaseGap
  let free := availMain - occupied
  match justify with
  | .start => (0, baseGap)
  | .center => (free / 2, baseGap)
  | .end_ => (free, baseGap)
  | .spaceBetween =>
    if count > 1 then
      let extraGap := (availMain - usedMain) / (count - 1)
      (0, max baseGap extraGap)
    else
      (0, baseGap)

/-- Compute cross-axis offset and allocated cross extent for a child under `Align`. -/
def computeCrossAlign (align : Align) (availCross intrinsicCross minCross maxCross : SubPx) : SubPx × SubPx :=
  match align with
  | .start =>
    let size := clampNat minCross maxCross intrinsicCross
    (0, size)
  | .center =>
    let size := clampNat minCross maxCross intrinsicCross
    ((availCross - size) / 2, size)
  | .«end» =>
    let size := clampNat minCross maxCross intrinsicCross
    (availCross - size, size)
  | .stretch =>
    let size := clampNat minCross maxCross (max intrinsicCross availCross)
    (0, size)

/-- Construct margin-inset outer and content rects in `SubPx` and round to device pixels via `Kernel.roundRect` / `Kernel.roundRectOut`. -/
def makeBoxRects (scale120 : Nat) (x y : Int) (w h : SubPx) (s : BoxStyle) :
    Rect × Rect × Rect × Rect × Rect :=
  let outerW := w - s.margin.horizontal
  let outerH := h - s.margin.vertical
  let rectSub : Rect :=
    { x := x + Int.ofNat s.margin.left,
      y := y + Int.ofNat s.margin.top,
      w := Int.ofNat outerW,
      h := Int.ofNat outerH }
  let contentW := outerW - s.padding.horizontal
  let contentH := outerH - s.padding.vertical
  let contentRectSub : Rect :=
    { x := rectSub.x + Int.ofNat s.padding.left,
      y := rectSub.y + Int.ofNat s.padding.top,
      w := Int.ofNat contentW,
      h := Int.ofNat contentH }
  let rectDev := roundRect scale120 rectSub
  let contentRectDev := roundRect scale120 contentRectSub
  let damageRectDev := roundRectOut scale120 rectSub
  (rectSub, contentRectSub, rectDev, contentRectDev, damageRectDev)

/-- Recursively compute the two-axis Flexbox and inline layout tree in `SubPx` and device pixels. -/
def layoutNode (scale120 : Nat) (focusOwner : Option EntityId) (focusColor : Color)
    (x y : Int) (availW availH : SubPx) : LayoutNode → ComputedBox
  | .box id s children =>
    let (rectSub, contentRectSub, rectDev, contentRectDev, damageRectDev) :=
      makeBoxRects scale120 x y availW availH s
    let cX : Int := contentRectSub.x
    let cY : Int := contentRectSub.y
    let cW := contentRectSub.w.toNat
    let cH := contentRectSub.h.toNat
    let measures := measureNode.measureNodeList cW children
    let count := children.length
    let totalBaseGap := if count > 1 then s.gap * (count - 1) else 0
    let availMain := (match s.axis with | .row => cW | .column => cH) - totalBaseGap
    let mainSizes := solveFlexMain s.axis availMain children measures
    let usedMain := mainSizes.sum
    let fullMain := match s.axis with | .row => cW | .column => cH
    let (startMain, stepGap) := computeJustifyOffsets s.justify fullMain usedMain s.gap count
    let laidChildren := layoutChildren scale120 focusOwner focusColor s.axis s.align cX cY cW cH
      startMain stepGap children mainSizes measures
    let isFocused := match id, focusOwner with
      | some eid, some owner => eid == owner
      | _, _ => false
    let fb := id.map fun _ => focusBorder isFocused rectDev focusColor
    ComputedBox.mk id s rectSub contentRectSub rectDev contentRectDev damageRectDev
      [] none none fb laidChildren
  | .text id s lineHeightSub runs =>
    let (rectSub, contentRectSub, rectDev, contentRectDev, damageRectDev) :=
      makeBoxRects scale120 x y availW availH s
    let cW := contentRectSub.w.toNat
    let (lines, _, _) := wrapInlineRuns cW lineHeightSub runs
    let isFocused := match id, focusOwner with
      | some eid, some owner => eid == owner
      | _, _ => false
    let fb := id.map fun _ => focusBorder isFocused rectDev focusColor
    ComputedBox.mk id s rectSub contentRectSub rectDev contentRectDev damageRectDev
      lines none none fb []
  | .scroll id s sc child =>
    let (rectSub, contentRectSub, rectDev, contentRectDev, damageRectDev) :=
      makeBoxRects scale120 x y availW availH s
    let vpX : Int := contentRectSub.x
    let vpY : Int := contentRectSub.y
    let vpW := contentRectSub.w.toNat
    let vpH := contentRectSub.h.toNat
    let (measW, measH) := measureNode vpW child
    let contentW := max sc.contentWidth (max vpW measW)
    let contentH := max sc.contentHeight (max vpH measH)
    let requestedY := match sc.revealCaret, child with
      | some (caret, length), .text _ textStyle lineH runs =>
        let lines := (wrapInlineRuns (contentW - textStyle.padding.horizontal) lineH runs).1
        let rows := editorRows lines length
        match rows[editorRowIndex rows caret]? with
        | some row => max (min sc.offsetY row.top) (min row.top (row.top + row.height - vpH))
        | none => sc.offsetY
      | _, _ => sc.offsetY
    let limX := scrollLimit contentW vpW
    let limY := scrollLimit contentH vpH
    let clampedOffX := scrollStep contentW vpW (min sc.offsetX limX) 0
    let clampedOffY := scrollStep contentH vpH (min requestedY limY) 0
    let childX : Int := vpX - Int.ofNat clampedOffX
    let childY : Int := vpY - Int.ofNat clampedOffY
    let laidChild := layoutNode scale120 focusOwner focusColor childX childY contentW contentH child
    let isFocused := match id, focusOwner with
      | some eid, some owner => eid == owner
      | _, _ => false
    let fb := id.map fun _ => focusBorder isFocused rectDev focusColor
    ComputedBox.mk id ({ s with clip := true }) rectSub contentRectSub rectDev contentRectDev damageRectDev
      [] (some (clampedOffX, clampedOffY)) (some (limX, limY)) fb [laidChild]
where
  layoutChildren (scale120 : Nat) (focusOwner : Option EntityId) (focusColor : Color)
      (axis : Axis) (align : Align) (originX originY : Int) (cW cH curMain stepGap : SubPx) :
      List LayoutNode → List SubPx → List (SubPx × SubPx) → List ComputedBox
    | [], _, _ => []
    | c :: cs, m :: ms, (mw, mh) :: mws =>
      let csStyle := c.styleOf
      let (childX, childY, childW, childH) :=
        match axis with
        | .row =>
          let (crossOff, crossSize) :=
            computeCrossAlign align cH mh
              (csStyle.minHeight + csStyle.margin.vertical)
              (csStyle.maxHeight + csStyle.margin.vertical)
          (originX + Int.ofNat curMain, originY + Int.ofNat crossOff, m, crossSize)
        | .column =>
          let (crossOff, crossSize) :=
            computeCrossAlign align cW mw
              (csStyle.minWidth + csStyle.margin.horizontal)
              (csStyle.maxWidth + csStyle.margin.horizontal)
          (originX + Int.ofNat crossOff, originY + Int.ofNat curMain, crossSize, m)
      let box := layoutNode scale120 focusOwner focusColor childX childY childW childH c
      box :: layoutChildren scale120 focusOwner focusColor axis align originX originY cW cH
        (curMain + m + stepGap) stepGap cs ms mws
    | _, _, _ => []

/-- Content-addressed layout cache key combining node identity/hash, viewport bounds, scale, and focus chrome. -/
structure LayoutCacheKey where
  nodeHash : UInt64
  availW : SubPx
  availH : SubPx
  scale120 : Nat
  focusOwner : Option EntityId
  focusColor : Color := 0
  deriving DecidableEq, Repr, Inhabited

/-- FNV-1a 64-bit hash combiner for `LayoutCacheKey`. -/
@[inline] def mixU64 (h v : UInt64) : UInt64 :=
  (h ^^^ v) * 1099511628211

@[inline] def hashLayoutCacheKey (k : LayoutCacheKey) : UInt64 :=
  let h0 : UInt64 := 14695981039346656037
  let h1 := mixU64 h0 k.nodeHash
  let h2 := mixU64 h1 k.availW.toUInt64
  let h3 := mixU64 h2 k.availH.toUInt64
  let h4 := mixU64 h3 k.scale120.toUInt64
  let focusVal : UInt64 := match k.focusOwner with
    | none => 0
    | some eid => eid.toUInt64 + 1
  mixU64 (mixU64 h4 focusVal) k.focusColor.toUInt64

@[inline] def mixBool (h : UInt64) (b : Bool) : UInt64 :=
  mixU64 h (if b then 1 else 0)

@[inline] def mixInt (h : UInt64) (z : Int) : UInt64 :=
  let tag : UInt64 := if z < 0 then 1 else 0
  mixU64 (mixU64 h tag) z.natAbs.toUInt64

@[inline] def mixOptNat (h : UInt64) (o : Option Nat) : UInt64 :=
  match o with
  | none => mixU64 h 0
  | some n => mixU64 (mixU64 h 1) n.toUInt64

@[inline] def hashEdges (h : UInt64) (e : Edges) : UInt64 :=
  mixU64 (mixU64 (mixU64 (mixU64 h e.top.toUInt64) e.right.toUInt64) e.bottom.toUInt64) e.left.toUInt64

@[inline] def hashRect (h : UInt64) (r : Rect) : UInt64 :=
  mixInt (mixInt (mixInt (mixInt h r.x) r.y) r.w) r.h

@[inline] def hashCornerRadii (h : UInt64) (c : CornerRadii) : UInt64 :=
  mixU64 (mixU64 (mixU64 (mixU64 h c.topLeft.toUInt64) c.topRight.toUInt64)
    c.bottomRight.toUInt64) c.bottomLeft.toUInt64

@[inline] def hashBorderStyle (h : UInt64) (b : BorderStyle) : UInt64 :=
  mixU64 (hashEdges h b.widths) b.color.toUInt64

@[inline] def hashShadowStyle (h : UInt64) (sh : ShadowStyle) : UInt64 :=
  let h1 := mixInt (mixInt h sh.offsetX) sh.offsetY
  let h2 := mixInt (mixU64 h1 sh.blur.toUInt64) sh.spread
  mixU64 h2 sh.color.toUInt64

@[inline] def hashTextStyle (h : UInt64) (ts : TextStyle) : UInt64 :=
  let roleTag : UInt64 := match ts.role with
    | .uiChrome => 1 | .editorialProse => 2 | .monoCode => 3 | .iconGlyph => 4
  let h1 := mixU64 (mixU64 (mixU64 (mixU64 (mixU64 h ts.fontId.toUInt64) ts.sizeSub.toUInt64)
    ts.lineHeightSub.toUInt64) ts.weight.toUInt64) ts.color.toUInt64
  let h2 := mixBool (mixBool (mixBool h1 ts.monospace) ts.italic) ts.underline
  mixBool (mixBool (mixU64 h2 roleTag) ts.tabularNums) ts.ligatures

/-- Mix every geometry- and `ComputedBox`-determining field of `BoxStyle` into `LayoutCache` node hashes (`W7-4` cure:
prevents false cache hits when `minHeight`/`maxHeight`/`minWidth`/`maxWidth`/padding/margin/align/paint change). -/
@[inline] def hashBoxStyleLayout (h : UInt64) (s : BoxStyle) : UInt64 :=
  let axisTag : UInt64 := match s.axis with | .row => 1 | .column => 2
  let alignTag : UInt64 := match s.align with
    | .start => 1 | .center => 2 | .«end» => 3 | .stretch => 4
  let justifyTag : UInt64 := match s.justify with
    | .start => 1 | .center => 2 | .end_ => 3 | .spaceBetween => 4
  let h1 := mixU64 (mixU64 (mixU64 h axisTag) alignTag) justifyTag
  let h2 := hashEdges (hashEdges h1 s.padding) s.margin
  let h3 := mixU64 (mixU64 (mixU64 (mixU64 h2 s.gap.toUInt64) s.basis.toUInt64) s.grow.toUInt64) s.shrink.toUInt64
  let h4 := mixU64 (mixU64 (mixU64 (mixU64 h3 s.minWidth.toUInt64) s.maxWidth.toUInt64)
    s.minHeight.toUInt64) s.maxHeight.toUInt64
  let h5 := hashShadowStyle (hashBorderStyle (hashCornerRadii (mixU64 h4 s.background.toUInt64) s.radii) s.border) s.shadow
  mixBool (mixBool (mixU64 h5 s.opacity.toUInt64) s.clip) s.clipRounded

def hashNatList (h : UInt64) : List Nat → UInt64
  | [] => mixU64 h 0
  | n :: ns => hashNatList (mixU64 (mixU64 h 1) n.toUInt64) ns

def hashShapedGlyphs (h : UInt64) : List ShapedGlyph → UInt64
  | [] => mixU64 h 0
  | g :: gs =>
    let h1 := mixU64 (mixU64 (mixU64 (mixU64 h 1) g.glyphId.toUInt64) g.cluster.toUInt64) g.xAdvance.toUInt64
    let h2 := mixInt (mixInt (mixInt h1 g.yAdvance) g.xOffset) g.yOffset
    let h3 := mixU64 (mixU64 (mixU64 (hashRect h2 g.atlasSrc) g.atlasPage.toUInt64)
      g.sizePx.1.toUInt64) g.sizePx.2.toUInt64
    let h4 := mixInt (mixInt h3 g.bearingPx.1) g.bearingPx.2
    let h5 := mixBool (mixBool (mixBool h4 g.isColor) g.isBreakOpportunity) g.isHardBreak
    let h6 := hashNatList h5 g.innerStops
    hashShapedGlyphs h6 gs

def hashInlineRuns (h : UInt64) : List InlineRun → UInt64
  | [] => mixU64 h 0
  | r :: rs =>
    let h1 := mixOptNat (mixOptNat (mixU64 h 1) r.editorStart) r.scalarLen
    let h2 := hashTextStyle h1 r.style
    let h3 := mixBool (mixBool (mixBool h2 r.allowBreakAfter) r.hardBreakAfter) r.isSynthetic
    let h4 := hashShapedGlyphs h3 r.glyphs
    hashInlineRuns h4 rs

@[inline] def hashScrollSpec (h : UInt64) (sc : ScrollSpec) : UInt64 :=
  let h1 := mixU64 (mixU64 (mixU64 (mixU64 h sc.offsetX.toUInt64) sc.offsetY.toUInt64)
    sc.contentWidth.toUInt64) sc.contentHeight.toUInt64
  let h2 := match sc.revealCaret with
    | none => mixU64 h1 0
    | some (c, l) => mixU64 (mixU64 (mixU64 h1 1) c.toUInt64) l.toUInt64
  mixU64 (mixBool h2 sc.showScrollbar) sc.scrollbarOpacity.toUInt64

/-- Structural 64-bit hash of a `LayoutNode` for `LayoutCache`, covering all layout-affecting
`BoxStyle`, `ScrollSpec`, and `InlineRun`/`ShapedGlyph` geometry inputs (`W7-4`). -/
def hashLayoutNode : LayoutNode → UInt64
  | .box id s children =>
    let h0 := mixU64 14695981039346656037 (match id with | none => 0 | some i => i.toUInt64 + 1)
    let h1 := hashBoxStyleLayout (mixU64 h0 11) s
    hashLayoutNodeList h1 children
  | .text id s lh runs =>
    let h0 := mixU64 14695981039346656037 (match id with | none => 0 | some i => i.toUInt64 + 2)
    let h1 := hashBoxStyleLayout (mixU64 h0 23) s
    let h2 := mixU64 h1 lh.toUInt64
    hashInlineRuns h2 runs
  | .scroll id s sc child =>
    let h0 := mixU64 14695981039346656037 (match id with | none => 0 | some i => i.toUInt64 + 3)
    let h1 := hashBoxStyleLayout (mixU64 h0 37) s
    let h2 := hashScrollSpec h1 sc
    mixU64 h2 (hashLayoutNode child)
where
  hashLayoutNodeList (acc : UInt64) : List LayoutNode → UInt64
    | [] => mixU64 acc 0
    | n :: ns => hashLayoutNodeList (mixU64 (mixU64 acc 1) (hashLayoutNode n)) ns

/-- Deterministic 64-bit FNV-1a/Mix64 of content plus constraints. Same bits as `hashLayoutCacheKey`. -/
@[inline] def hashLayoutKey (k : LayoutCacheKey) : UInt64 :=
  hashLayoutCacheKey k

/-- Content-hashed layout cache. The bounded LRU (`cap := 512`) is the store;
`entries` mirrors it so existing `HashCache` field access still typechecks.
Defaults keep `{}` and every current caller valid. -/
structure LayoutCache where
  entries : List (UInt64 × ComputedBox) := []
  lru : LeanUI.V2.LruCache ComputedBox := { cap := 512 }
  hits : Nat := 0
  misses : Nat := 0
  deriving Inhabited

namespace LayoutCache

@[inline] def lookup (c : LayoutCache) (hash : LayoutCacheKey → UInt64) (k : LayoutCacheKey) :
    Option ComputedBox :=
  c.lru.lookup hash k

/-- Insert into the bounded LRU and keep `entries` equal to the surviving window. -/
def insert (c : LayoutCache) (hash : LayoutCacheKey → UInt64) (k : LayoutCacheKey)
    (v : ComputedBox) : LayoutCache :=
  let lru' := c.lru.insert hash k v
  { c with lru := lru', entries := lru'.entries }

/-- Hits per thousand lookups. Zero when nothing has been looked up. -/
def hitRatePermille (c : LayoutCache) : Nat :=
  let total := c.hits + c.misses
  if total = 0 then 0 else c.hits * 1000 / total

end LayoutCache

/-- Compute or retrieve a cached `ComputedBox`. Hits and misses are counted. -/
def layoutWithCache (cache : LayoutCache) (scale120 : Nat) (focusOwner : Option EntityId)
    (focusColor : Color) (availW availH : SubPx) (root : LayoutNode) : ComputedBox × LayoutCache :=
  let key : LayoutCacheKey := {
    nodeHash := hashLayoutNode root
    availW := availW
    availH := availH
    scale120 := scale120
    focusOwner := focusOwner
    focusColor := focusColor
  }
  match cache.lookup hashLayoutKey key with
  | some computed =>
    let lru' := cache.lru.touch hashLayoutKey key
    (computed, { cache with hits := cache.hits + 1, lru := lru', entries := lru'.entries })
  | none =>
    let computed := layoutNode scale120 focusOwner focusColor 0 0 availW availH root
    let cache' := cache.insert hashLayoutKey key computed
    (computed, { cache' with misses := cache.misses + 1 })

end LeanUI

namespace LeanUI.Text

/-- Stroke radius (tenths of a view unit) whose rendered stroke on a raster drawn 1:1
at `strokePx` device px across a `rasterW`-px-wide raster matches the shared 2px
widget border weight. Clamped so thin rasters keep anti-aliasable coverage.
Defined here, not in `LeanUI.Text`, so pure widgets (`MermaidSvg`) need no FFI import. -/
def iconStrokeTenthsForPxWidth (rasterW : Nat) : Nat :=
  max 4 ((1600 + rasterW / 2) / max 1 rasterW)

end LeanUI.Text
