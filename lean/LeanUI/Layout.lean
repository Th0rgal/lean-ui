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

/-- Tail-recursive wrap. Glyphs stay in an `Array` until each `WrappedLine` is emitted. -/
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
  endX : SubPx := 0
  start : Nat
  stops : List (Nat × SubPx)
  top : SubPx
  height : SubPx
  deriving Inhabited

/-- Coalesce consecutive positioned glyphs sharing an identical `cluster` (e.g. base + combining mark)
    and subdivide multi-scalar ligature spans (`c1 > c0 + 1`, e.g. `"->"` in `Lilex`) into monotone
    per-scalar visual stops (`ClusterCaretSpec.subdivideClusterSpan`). -/
private def expandRowStops (rawStops : List (Nat × SubPx)) : List (Nat × SubPx) := Id.run do
  -- 1. Deduplicate consecutive equal cluster IDs, keeping the leading glyph's visual X
  let mut dedup : Array (Nat × SubPx) := #[]
  for p in rawStops do
    match dedup.back? with
    | some prev => if prev.1 != p.1 then dedup := dedup.push p
    | none => dedup := dedup.push p
  -- 2. Subdivide monotone multi-scalar ligature intervals `(c0, x0) .. (c1, x1)`
  let n := dedup.size
  if n ≤ 1 then return dedup.toList
  let mut out : Array (Nat × SubPx) := #[]
  for i in [0 : n - 1] do
    let (c0, x0) := dedup[i]!
    let (c1, x1) := dedup[i + 1]!
    if c1 > c0 + 1 && x1 ≥ x0 && c1 - c0 ≤ 16 then
      let k := c1 - c0
      for j in [0 : k] do
        out := out.push (c0 + j, x0 + ((x1 - x0) * j) / k)
    else
      out := out.push (c0, x0)
  out := out.push dedup[n - 1]!
  return out.toList

/-- Resolve empty lines and soft-wrap boundaries against the displayed glyph clusters.
A shared boundary belongs to the start of the following wrapped row. -/
def editorRows (lines : List WrappedLine) (length : Nat) : List EditorRow := Id.run do
  let mut rows := []
  let mut next := length
  for line in lines.reverse do
    let last := rows.isEmpty
    let stop := next - (if !last && line.hardBreakAfter then 1 else 0)
    -- Subdivide the final cluster before giving the shared insertion stop
    -- to the next row. Its visual right edge still belongs to this row.
    let expanded := expandRowStops (line.glyphs.map (fun g => (g.glyph.cluster, g.relX)) ++ [(stop, line.widthSub)])
    let stops := if last || line.hardBreakAfter then expanded else expanded.filter (·.1 != stop)
    let first := stops.foldl (fun n p => min n p.1) stop
    rows := { start := first, endX := line.widthSub, stops, top := line.ySub, height := line.heightSub } :: rows
    next := first
  return rows

def editorRowIndex (rows : List EditorRow) (caret : Nat) : Nat :=
  (rows.takeWhile (·.start ≤ caret)).length - 1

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

/-- Compute content-relative `SubPx` selection highlight rectangles across `rows` for scalar
    range `[selMin, selMax)` (`selMin < selMax`). -/
def selectionRectsForRows (rows : List EditorRow) (selMin selMax : Nat) : List Rect := Id.run do
  if selMin ≥ selMax || rows.isEmpty then return []
  let mut rects : Array Rect := #[]
  let n := rows.length
  for i in [0 : n] do
    let row := rows[i]!
    let rowEnd : Nat :=
      if i + 1 < n then rows[i + 1]!.start
      else match row.stops.getLast? with | some (p, _) => max row.start p | none => row.start
    if selMax > row.start && selMin < max (row.start + 1) rowEnd then
      let xFor (pos : Nat) : SubPx :=
        match row.stops.find? (fun p => p.1 ≥ pos) with
        | some (_, x) => x
        | none => match row.stops.getLast? with | some (_, x) => x | none => 0
      let x0 : SubPx := xFor (max selMin row.start)
      let x1 : SubPx :=
        if selMax ≥ rowEnd && i + 1 < n then
          if Nat.blt x0 row.endX then row.endX else x0 + pxToSub 4
        else
          xFor selMax
      let w := max (pxToSub 2) (max x0 x1 - min x0 x1)
      rects := rects.push {
        x := Int.ofNat (min x0 x1)
        y := Int.ofNat row.top
        w := Int.ofNat w
        h := Int.ofNat (max (pxToSub 2) row.height)
      }
  return rects.toList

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
    -- A single run starts at x=0, so it never wraps internally. Intrinsic
    -- measurement only needs its extent, not a freshly positioned glyph list.
    let (textW, textH) := match runs with
      | [r] => (r.advance, if r.glyphs.isEmpty && !r.hardBreakAfter then 0 else max r.style.lineHeightSub lineHeightSub)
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
        | some row => max (min sc.offsetY row.top) (row.top + row.height - vpH)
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

/-- Content-addressed layout cache key combining node identity/hash, viewport bounds, and scale. -/
structure LayoutCacheKey where
  nodeHash : UInt64
  availW : SubPx
  availH : SubPx
  scale120 : Nat
  focusOwner : Option EntityId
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
  mixU64 h4 focusVal

/-- Structural 64-bit hash of a `LayoutNode` for `LayoutCache`. -/
def hashLayoutNode : LayoutNode → UInt64
  | .box id s children =>
    let h0 := mixU64 14695981039346656037 (match id with | none => 0 | some i => i.toUInt64 + 1)
    let h1 := mixU64 h0 s.basis.toUInt64
    let h2 := mixU64 h1 s.grow.toUInt64
    let h3 := mixU64 h2 s.gap.toUInt64
    hashLayoutNodeList h3 children
  | .text id s lh runs =>
    let h0 := mixU64 14695981039346656037 (match id with | none => 0 | some i => i.toUInt64 + 2)
    let h1 := mixU64 h0 s.basis.toUInt64
    let h2 := mixU64 h1 lh.toUInt64
    mixU64 h2 runs.length.toUInt64
  | .scroll id s sc child =>
    let h0 := mixU64 14695981039346656037 (match id with | none => 0 | some i => i.toUInt64 + 3)
    let h1 := mixU64 h0 sc.offsetX.toUInt64
    let h2 := mixU64 h1 sc.offsetY.toUInt64
    let h3 := mixU64 h2 s.basis.toUInt64
    mixU64 (mixU64 h3 (hash sc.revealCaret)) (hashLayoutNode child)
where
  hashLayoutNodeList (acc : UInt64) : List LayoutNode → UInt64
    | [] => acc
    | n :: ns => hashLayoutNodeList (mixU64 acc (hashLayoutNode n)) ns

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
