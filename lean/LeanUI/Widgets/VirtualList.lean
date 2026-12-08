import LeanUI.V2Defs
import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
/-!
# LeanUI.Widgets.VirtualList — Variable-Height Virtualized List (`0` FFI)

Pure variable-height virtualized list anchored via `Kernel.scrollLimit` / `Kernel.scrollStep`
and `ScrollSpec`. Computes the visible item slice
`(firstIdx, lastIdx, topSpacerSub, bottomSpacerSub, visibleItems)` and constructs a
`WidgetNode.scrollClip` tree so large transcripts only lay out visible cards while
preserving exact scroll geometry and bottom-pinned follow mode.

Streaming append and history prepend go through `LeanUI.V2.ScrollAnchor`:
`captureScrollAnchor` records the first visible row, `prependVirtualItems` /
`appendVirtualItems` reanchor with `reanchorScrollOnPrepend` / `reanchorScrollOnAppend`,
and `anchorViewportY` stays put (zero layout jump). `VirtualHeightIndex` answers the
same window in `O(log N)` via `computeVirtualWindowFast`.
-/
namespace LeanUI.Widgets

open LeanUI.V2 (ScrollAnchor reanchorScrollOnPrepend reanchorScrollOnAppend anchorViewportY)

/-- Clamp a scroll offset `offsetSub` into `[0, scrollLimit contentSub viewportSub]`
using `Kernel.scrollStep` and `Kernel.scrollLimit`. -/
@[inline] def clampScrollOffset (contentSub viewportSub offsetSub : SubPx) : SubPx :=
  let lim := scrollLimit contentSub viewportSub
  min lim (scrollStep contentSub viewportSub (min offsetSub lim) 0)

/-- Metadata for a single variable-height item in a virtualized list. -/
structure VirtualItemMeta (α : Type) where
  id : EntityId
  estimatedHeightSub : SubPx
  measuredHeightSub : Option SubPx := none
  payload : α
  deriving Repr, Inhabited

namespace VirtualItemMeta

/-- Effective item height in `SubPx` (`measuredHeightSub` if available, else `estimatedHeightSub`). -/
@[inline] def effectiveHeightSub {α : Type} (item : VirtualItemMeta α) : SubPx :=
  max (pxToSub 1) (item.measuredHeightSub.getD item.estimatedHeightSub)

end VirtualItemMeta

/-- Positioned virtual item within the full vertical list coordinate space. -/
structure PositionedVirtualItem (α : Type) where
  index : Nat
  topSub : SubPx
  heightSub : SubPx
  item : VirtualItemMeta α
  deriving Repr, Inhabited

namespace PositionedVirtualItem

@[inline] def bottomSub {α : Type} (p : PositionedVirtualItem α) : SubPx :=
  p.topSub + p.heightSub

end PositionedVirtualItem

/-- Computed visible window slice of a variable-height virtualized list. -/
structure VirtualWindow (α : Type) where
  firstIdx : Nat
  lastIdx : Nat
  topSpacerSub : SubPx
  bottomSpacerSub : SubPx
  totalContentHeightSub : SubPx
  clampedOffsetY : SubPx
  pinnedToBottom : Bool
  visibleItems : List (PositionedVirtualItem α)
  deriving Repr, Inhabited

/-- Configuration for a variable-height `VirtualList`. -/
structure VirtualListConfig where
  viewportWidthSub : SubPx
  viewportHeightSub : SubPx
  itemGapSub : SubPx := pxToSub 12
  padding : Edges := Edges.all (pxToSub 16)
  overscanSub : SubPx := pxToSub 96
  pinnedToBottom : Bool := false
  scrollWidgetId : Option WidgetId := some 200
  deriving DecidableEq, Repr, Inhabited

/-- Place a list of `VirtualItemMeta` sequentially top-to-bottom with `gapSub` spacing. -/
def placeVirtualItems {α : Type} (gapSub : SubPx) :
    Nat → SubPx → List (VirtualItemMeta α) → List (PositionedVirtualItem α) × SubPx
  | _, curY, [] => ([], curY)
  | idx, curY, it :: rest =>
    let h := it.effectiveHeightSub
    let pos : PositionedVirtualItem α := {
      index := idx
      topSub := curY
      heightSub := h
      item := it
    }
    let nextY := if rest.isEmpty then curY + h else curY + h + gapSub
    let (tail, totalH) := placeVirtualItems gapSub (idx + 1) nextY rest
    (pos :: tail, totalH)

/-- Compute the visible item slice `(firstIdx, lastIdx, topSpacerSub, bottomSpacerSub, visibleItems)`
for a given `rawOffsetY` and `VirtualListConfig`. -/
def computeVirtualWindow {α : Type} (cfg : VirtualListConfig) (rawOffsetY : SubPx)
    (items : List (VirtualItemMeta α)) : VirtualWindow α :=
  let (placed, bodyHeightSub) := placeVirtualItems cfg.itemGapSub 0 0 items
  let totalContentH := bodyHeightSub + cfg.padding.vertical
  let maxScroll := scrollLimit totalContentH cfg.viewportHeightSub
  let targetOffset :=
    if cfg.pinnedToBottom then maxScroll
    else clampScrollOffset totalContentH cfg.viewportHeightSub rawOffsetY
  let isAtBottom := targetOffset >= maxScroll
  let winTop : SubPx := targetOffset - min targetOffset cfg.overscanSub
  let winBottom : SubPx := targetOffset + cfg.viewportHeightSub + cfg.overscanSub
  let visible := placed.filter fun p =>
    let itemStart := cfg.padding.top + p.topSub
    let itemEnd := cfg.padding.top + p.bottomSub
    itemEnd >= winTop && itemStart <= winBottom
  match visible with
  | [] =>
    { firstIdx := 0
      lastIdx := 0
      topSpacerSub := bodyHeightSub
      bottomSpacerSub := 0
      totalContentHeightSub := totalContentH
      clampedOffsetY := targetOffset
      pinnedToBottom := isAtBottom
      visibleItems := [] }
  | first :: _ =>
    let last := visible.getLastD first
    let topSpacer := first.topSub
    let bottomSpacer := bodyHeightSub - last.bottomSub
    { firstIdx := first.index
      lastIdx := last.index
      topSpacerSub := topSpacer
      bottomSpacerSub := bottomSpacer
      totalContentHeightSub := totalContentH
      clampedOffsetY := targetOffset
      pinnedToBottom := isAtBottom
      visibleItems := visible }

/-- Step a `VirtualList` vertical scroll state by `deltaY` (in `SubPx`), updating
`pinnedToBottom` automatically when reaching or leaving the bottom boundary. -/
def stepVirtualScroll {α : Type} (cfg : VirtualListConfig) (currentOffsetY : SubPx)
    (deltaY : Int) (items : List (VirtualItemMeta α)) : SubPx × Bool :=
  let (_, bodyHeightSub) := placeVirtualItems cfg.itemGapSub 0 0 items
  let totalContentH := bodyHeightSub + cfg.padding.vertical
  let maxScroll := scrollLimit totalContentH cfg.viewportHeightSub
  let nextOffset := min maxScroll (scrollStep totalContentH cfg.viewportHeightSub currentOffsetY deltaY)
  (nextOffset, nextOffset >= maxScroll)

/-- Build a `WidgetNode.scrollClip` tree for a variable-height virtualized list.
Only `window.visibleItems` are instantiated via `renderItem`; `topSpacerSub` and
`bottomSpacerSub` preserve exact scroll geometry. -/
def buildVirtualListWidget {α : Type} (theme : Theme) (cfg : VirtualListConfig)
    (rawOffsetY : SubPx) (items : List (VirtualItemMeta α))
    (renderItem : PositionedVirtualItem α → WidgetNode) :
    VirtualWindow α × WidgetNode :=
  let pal := theme.palette
  let win := computeVirtualWindow cfg rawOffsetY items
  let innerW := cfg.viewportWidthSub - cfg.padding.horizontal
  let topSpacerList : List WidgetNode :=
    if win.topSpacerSub > 0 then
      [WidgetNode.box (BoxStyle.col 0 |>.withFixedSize innerW win.topSpacerSub)]
    else []
  let bottomSpacerList : List WidgetNode :=
    if win.bottomSpacerSub > 0 then
      [WidgetNode.box (BoxStyle.col 0 |>.withFixedSize innerW win.bottomSpacerSub)]
    else []
  let renderedVisible : List WidgetNode := win.visibleItems.map renderItem
  -- Note: when spacers are included, compensate for the extra gap between spacer and items
  -- by using an inner visible-items column with `cfg.itemGapSub` inside an outer 0-gap column.
  let visibleColumn : WidgetNode :=
    WidgetNode.box
      (BoxStyle.col cfg.itemGapSub)
      renderedVisible
  let trackChildren : List WidgetNode :=
    topSpacerList ++ [visibleColumn] ++ bottomSpacerList
  let contentTrack : WidgetNode :=
    WidgetNode.box
      (BoxStyle.col 0
        |>.withPadding cfg.padding
        |>.withFixedSize cfg.viewportWidthSub win.totalContentHeightSub)
      trackChildren
  let scrollSpec : ScrollSpec := {
    offsetX := 0
    offsetY := win.clampedOffsetY
    contentWidth := cfg.viewportWidthSub
    contentHeight := win.totalContentHeightSub
  }
  let scrollNode : WidgetNode :=
    WidgetNode.scrollClip
      (BoxStyle.col 0
        |>.withFixedSize cfg.viewportWidthSub cfg.viewportHeightSub
        |>.withBg pal.canvas)
      scrollSpec
      contentTrack
      cfg.scrollWidgetId
  (win, scrollNode)

/-! ## Scroll anchor (zero layout jump)

`ScrollAnchor` lives in `LeanUI.V2`. Prepend shifts `offsetY` and `scrollLimit` by the
inserted body height, so the anchored row keeps `anchorViewportY`. Unpinned append leaves
`offsetY` alone. A bottom-pinned list follows the new limit. -/

/-- Prefix body height of `count` items, including the gap after every item except the last. -/
def prefixBodyHeight {α : Type} (gapSub : SubPx) (items : List (VirtualItemMeta α))
    (count : Nat) : SubPx :=
  let rec go : Nat → List (VirtualItemMeta α) → SubPx
    | 0, _ => 0
    | _, [] => 0
    | n + 1, it :: rest =>
      let h := it.effectiveHeightSub
      if n = 0 || rest.isEmpty then h else h + gapSub + go n rest
  go count items

/-- Content-space y of item `index` (padding top plus the body prefix before it). -/
def itemContentY (cfg : VirtualListConfig) (gapItemsPrefix : SubPx) : SubPx :=
  cfg.padding.top + gapItemsPrefix

/-- Capture the anchor on the first visible row. Empty windows anchor at the viewport top. -/
def captureScrollAnchor {α : Type} (cfg : VirtualListConfig)
    (items : List (VirtualItemMeta α)) (rawOffsetY : SubPx) : ScrollAnchor :=
  let win := computeVirtualWindow cfg rawOffsetY items
  let lim : Int := win.totalContentHeightSub - min win.totalContentHeightSub cfg.viewportHeightSub
  match win.visibleItems with
  | [] =>
    { index := 0
      anchorViewportY := anchorViewportY 0 win.clampedOffsetY
      offsetY := win.clampedOffsetY
      scrollLimit := lim
      pinnedToBottom := win.pinnedToBottom }
  | first :: _ =>
    let contentY : Int :=
      itemContentY cfg (prefixBodyHeight cfg.itemGapSub items first.index)
    { index := first.index
      anchorViewportY := anchorViewportY contentY win.clampedOffsetY
      offsetY := win.clampedOffsetY
      scrollLimit := lim
      pinnedToBottom := win.pinnedToBottom }

/-- Height inserted above the previous first item: new rows plus the gap that now separates them. -/
def prependDelta {α : Type} (gapSub : SubPx) (newPrefix : List (VirtualItemMeta α)) : SubPx :=
  let (placed, body) := placeVirtualItems gapSub 0 0 newPrefix
  if placed.isEmpty then 0 else body + gapSub

/-- Prepend history above the anchor. The returned offset keeps `anchorViewportY` (0 jump). -/
def prependVirtualItems {α : Type} (cfg : VirtualListConfig) (anchor : ScrollAnchor)
    (newPrefix existing : List (VirtualItemMeta α)) :
    List (VirtualItemMeta α) × ScrollAnchor × SubPx :=
  let delta := prependDelta cfg.itemGapSub newPrefix
  let next := reanchorScrollOnPrepend anchor delta
  let items := newPrefix ++ existing
  let shifted : ScrollAnchor := { next with index := anchor.index + newPrefix.length }
  (items, shifted, (max 0 shifted.offsetY).toNat)

/-- Append a streaming tail. Unpinned viewports keep `offsetY`; pinned ones follow the new bottom. -/
def appendVirtualItems {α : Type} (cfg : VirtualListConfig) (anchor : ScrollAnchor)
    (existing tail : List (VirtualItemMeta α)) :
    List (VirtualItemMeta α) × ScrollAnchor × SubPx :=
  let delta :=
    if existing.isEmpty then prefixBodyHeight cfg.itemGapSub tail tail.length
    else prependDelta cfg.itemGapSub tail
  let next := reanchorScrollOnAppend anchor delta
  (existing ++ tail, next, (max 0 next.offsetY).toNat)

/-- Replace one measured height. A growth at or above the anchor shifts the offset by the delta;
a change strictly below the viewport does not move it. Either way the anchor row does not jump. -/
def updateMeasuredHeight {α : Type} (_cfg : VirtualListConfig) (anchor : ScrollAnchor)
    (items : List (VirtualItemMeta α)) (index : Nat) (measured : SubPx) :
    List (VirtualItemMeta α) × ScrollAnchor × SubPx :=
  let rec rewrite : Nat → List (VirtualItemMeta α) → SubPx × List (VirtualItemMeta α)
    | _, [] => (0, [])
    | 0, it :: rest =>
      let old := it.effectiveHeightSub
      let next := { it with measuredHeightSub := some (max (pxToSub 1) measured) }
      let grown := next.effectiveHeightSub
      (grown - old, next :: rest)
    | n + 1, it :: rest =>
      let (d, tail) := rewrite n rest
      (d, it :: tail)
  let (deltaNat, nextItems) := rewrite index items
  let delta : Int := deltaNat
  let nextAnchor :=
    if index < anchor.index then reanchorScrollOnPrepend anchor deltaNat
    else if anchor.pinnedToBottom then reanchorScrollOnAppend anchor deltaNat
    else { anchor with scrollLimit := anchor.scrollLimit + delta }
  (nextItems, nextAnchor, (max 0 nextAnchor.offsetY).toNat)

/-- Viewport y of item `index` after a prepend. Equals the captured `anchorViewportY` (0 jump). -/
def prependAnchorViewportY {α : Type} (cfg : VirtualListConfig)
    (items : List (VirtualItemMeta α)) (rawOffsetY : SubPx)
    (newPrefix : List (VirtualItemMeta α)) : Int :=
  let before := captureScrollAnchor cfg items rawOffsetY
  let (all, shifted, _) := prependVirtualItems cfg before newPrefix items
  let contentY : Int :=
    itemContentY cfg (prefixBodyHeight cfg.itemGapSub all shifted.index)
  anchorViewportY contentY shifted.offsetY

/-- Viewport y of the anchored item after an unpinned append. Unchanged (0 jump). -/
def appendAnchorViewportY {α : Type} (cfg : VirtualListConfig)
    (items : List (VirtualItemMeta α)) (rawOffsetY : SubPx)
    (tail : List (VirtualItemMeta α)) : Int :=
  let before := captureScrollAnchor cfg items rawOffsetY
  let unpinned : ScrollAnchor := { before with pinnedToBottom := false }
  let contentY : Int :=
    itemContentY cfg (prefixBodyHeight cfg.itemGapSub items unpinned.index)
  let (_, shifted, _) := appendVirtualItems cfg unpinned items tail
  anchorViewportY contentY shifted.offsetY

/-! ## `VirtualHeightIndex` — `O(log N)` window

`offsets[i]` is the body y of item `i`. `heights[i]` is its effective height.
`totalBodyHeightSub` matches `placeVirtualItems`. `findFirstVisible` is binary search. -/

structure VirtualHeightIndex (α : Type) where
  items : Array (VirtualItemMeta α)
  offsets : Array SubPx
  heights : Array SubPx
  totalBodyHeightSub : SubPx
  deriving Repr, Inhabited

namespace VirtualHeightIndex

def ofList {α : Type} (gapSub : SubPx) (items : List (VirtualItemMeta α)) : VirtualHeightIndex α :=
  let arr := items.toArray
  match items with
  | [] => { items := arr, offsets := #[], heights := #[], totalBodyHeightSub := 0 }
  | head :: _ =>
    Id.run do
      let mut offsets : Array SubPx := Array.mkEmpty arr.size
      let mut heights : Array SubPx := Array.mkEmpty arr.size
      let mut y : SubPx := 0
      for i in [:arr.size] do
        let h := (arr[i]?.getD head).effectiveHeightSub
        offsets := offsets.push y
        heights := heights.push h
        let gap := if i + 1 = arr.size then 0 else gapSub
        y := y + h + gap
      return { items := arr, offsets, heights, totalBodyHeightSub := y }

/-- Largest `i` with `offsets[i] ≤ target`, or `0` when the list is empty. `O(log N)`. -/
def findFirstAtOrBefore {α : Type} (idx : VirtualHeightIndex α) (target : SubPx) : Nat :=
  if idx.offsets.isEmpty then 0
  else
    let rec go (lo hi : Nat) : Nat :=
      if hi ≤ lo + 1 then lo
      else
        let mid := (lo + hi) / 2
        if idx.offsets[mid]! ≤ target then go mid hi else go lo mid
    go 0 idx.offsets.size

/-- Smallest `i` whose bottom is at or below `bodyY`, clamped to the last item. `O(log N)`. -/
def findLastReaching {α : Type} (idx : VirtualHeightIndex α) (bodyY : SubPx) : Nat :=
  if idx.offsets.isEmpty then 0
  else
    let i := findFirstAtOrBefore idx bodyY
        let bottom := idx.offsets[i]?.getD 0 + idx.heights[i]?.getD 0
    if bodyY < bottom then i else min (i + 1) (idx.offsets.size - 1)

end VirtualHeightIndex

/-- Same window as `computeVirtualWindow`, located by binary search on `VirtualHeightIndex`. -/
def computeVirtualWindowFast {α : Type} (cfg : VirtualListConfig) (rawOffsetY : SubPx)
    (items : List (VirtualItemMeta α)) : VirtualWindow α :=
  let idx := VirtualHeightIndex.ofList cfg.itemGapSub items
  let totalContentH := idx.totalBodyHeightSub + cfg.padding.vertical
  let maxScroll := scrollLimit totalContentH cfg.viewportHeightSub
  let targetOffset :=
    if cfg.pinnedToBottom then maxScroll
    else clampScrollOffset totalContentH cfg.viewportHeightSub rawOffsetY
  let isAtBottom := targetOffset >= maxScroll
  let winTop : SubPx := targetOffset - min targetOffset cfg.overscanSub
  let winBottom : SubPx := targetOffset + cfg.viewportHeightSub + cfg.overscanSub
  if idx.items.isEmpty then
    { firstIdx := 0
      lastIdx := 0
      topSpacerSub := 0
      bottomSpacerSub := 0
      totalContentHeightSub := totalContentH
      clampedOffsetY := targetOffset
      pinnedToBottom := isAtBottom
      visibleItems := [] }
  else
    let bodyTop := winTop - min winTop cfg.padding.top
    let bodyBottom := winBottom - min winBottom cfg.padding.top
    let firstI := idx.findLastReaching bodyTop
    let lastGuess := idx.findFirstAtOrBefore (bodyBottom - min bodyBottom 1)
    let lastI := max firstI lastGuess
    let fallback? := idx.items[0]?
    let rec take (i fuel : Nat) (acc : List (PositionedVirtualItem α)) :
        List (PositionedVirtualItem α) :=
      if fuel = 0 then acc.reverse
      else if i > lastI || i ≥ idx.items.size then acc.reverse
      else
        let top := idx.offsets[i]?.getD 0
        let h := idx.heights[i]?.getD (pxToSub 1)
        let itemStart := cfg.padding.top + top
        let itemEnd := cfg.padding.top + top + h
        match idx.items[i]? <|> fallback? with
        | none => take (i + 1) (fuel - 1) acc
        | some it =>
        let pos : PositionedVirtualItem α := {
          index := i
          topSub := top
          heightSub := h
          item := it
        }
        if itemEnd >= winTop && itemStart <= winBottom then
          take (i + 1) (fuel - 1) (pos :: acc)
        else
          take (i + 1) (fuel - 1) acc
    let visible := take firstI (lastI + 1 - firstI) []
    match visible with
    | [] =>
      { firstIdx := 0
        lastIdx := 0
        topSpacerSub := idx.totalBodyHeightSub
        bottomSpacerSub := 0
        totalContentHeightSub := totalContentH
        clampedOffsetY := targetOffset
        pinnedToBottom := isAtBottom
        visibleItems := [] }
    | first :: _ =>
      let last := visible.getLastD first
      { firstIdx := first.index
        lastIdx := last.index
        topSpacerSub := first.topSub
        bottomSpacerSub := idx.totalBodyHeightSub - last.bottomSub
        totalContentHeightSub := totalContentH
        clampedOffsetY := targetOffset
        pinnedToBottom := isAtBottom
        visibleItems := visible }

end LeanUI.Widgets
