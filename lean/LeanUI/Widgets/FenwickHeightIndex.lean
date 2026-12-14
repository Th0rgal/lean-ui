import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.Style
/-!
# LeanUI.Widgets.FenwickHeightIndex — `O(log N)` Binary Indexed Tree for Variable-Height Virtual Lists

Replaces `O(N)` per-frame prefix scans and fixed average height estimates (such as `RelayDesktop`'s
`threadCount * 84`) with an exact `O(log N)` Fenwick tree (1-indexed Binary Indexed Tree) over item
heights in `SubPx`:
- `ofHeights` constructs the index in `O(N)` linear time.
- `setHeight` updates any item's measured height in `O(log N)` using signed `Int` deltas (immune to
  `Nat` truncated-subtraction underflow when an item shrinks).
- `totalHeight` returns the exact total height in `O(1)`.
- `prefixSum k` returns the exact sum of the first `k` heights in `O(log N)`.
- `locate ySub` finds `(itemIdx, intraItemOffsetSub)` via `O(log N)` binary lifting, enabling smooth
  sub-item pixel scrolling even through single messages/blocks taller than the viewport.
-/
namespace LeanUI.Widgets

/-- 1-indexed Fenwick tree (`tree[1..n]`) paired with current per-item heights (`heights[0..n-1]`)
    and `O(1)` cached `totalSub`. -/
structure FenwickHeightTree where
  heights : Array SubPx := #[]
  tree : Array SubPx := #[0]
  totalSub : SubPx := 0
  deriving Repr, Inhabited, BEq

namespace FenwickHeightTree

/-- Lowest set bit `i & (-i)` of a positive 1-based Fenwick index `i`. -/
@[inline] def lsb (i : Nat) : Nat :=
  let u : UInt64 := i.toUInt64
  (u &&& (0 - u)).toNat

/-- Number of indexed items. -/
@[inline] def size (t : FenwickHeightTree) : Nat :=
  t.heights.size

/-- `O(1)` exact sum of all item heights. -/
@[inline] def totalHeight (t : FenwickHeightTree) : SubPx :=
  t.totalSub

/-- Build a `FenwickHeightTree` in `O(N)` time from an array of item heights in `SubPx`. -/
def ofHeights (hs : Array SubPx) : FenwickHeightTree := Id.run do
  let n := hs.size
  let mut tree : Array SubPx := Array.replicate (n + 1) 0
  let mut tot : SubPx := 0
  for idx in [0:n] do
    let h := hs[idx]!
    tot := tot + h
    let i1 := idx + 1
    tree := tree.set! i1 (tree[i1]! + h)
    let parent := i1 + lsb i1
    if parent ≤ n then
      tree := tree.set! parent (tree[parent]! + tree[i1]!)
  return { heights := hs, tree, totalSub := tot }

/-- Update item `idx`'s height to `newH` in `O(log N)` time using signed `Int` delta arithmetic. -/
def setHeight (t : FenwickHeightTree) (idx : Nat) (newH : SubPx) : FenwickHeightTree := Id.run do
  let n := t.heights.size
  if idx ≥ n then return t
  let oldH := t.heights[idx]!
  if oldH == newH then return t
  let delta : Int := (newH : Int) - (oldH : Int)
  let nextHeights := t.heights.set! idx newH
  let nextTot : SubPx := max 0 ((t.totalSub : Int) + delta) |>.toNat
  let mut nextTree := t.tree
  let mut i := idx + 1
  while i ≤ n do
    let step := max 1 (lsb i)
    let updated : SubPx := max 0 ((nextTree[i]! : Int) + delta) |>.toNat
    nextTree := nextTree.set! i updated
    i := i + step
  return { heights := nextHeights, tree := nextTree, totalSub := nextTot }

/-- Append a new item of height `h` at the end of the tree in `O(log N)` time. -/
def pushHeight (t : FenwickHeightTree) (h : SubPx) : FenwickHeightTree := Id.run do
  let nextHeights := t.heights.push h
  let n := nextHeights.size
  -- Sum over `(n - lsb n + 1 .. n - 1]` by querying trailing children in `O(log N)`
  let span := lsb n
  let mut slotSum : SubPx := h
  let mut step : Nat := 1
  while step < span do
    let child := n - step
    if child < t.tree.size then
      slotSum := slotSum + t.tree[child]!
    step := step * 2
  return {
    heights := nextHeights
    tree := t.tree.push slotSum
    totalSub := t.totalSub + h
  }

/-- `O(log N)` prefix sum of the first `count` items (`heights[0] + ... + heights[count - 1]`). -/
def prefixSum (t : FenwickHeightTree) (count : Nat) : SubPx := Id.run do
  let n := t.heights.size
  let mut i := min count n
  let mut acc : SubPx := 0
  while i > 0 do
    acc := acc + t.tree[i]!
    let step := max 1 (lsb i)
    i := i - min i step
  return acc

/-- Highest power of two `≤ n` (`0` when `n == 0`). -/
private def highestBit (n : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let mut p : Nat := 1
  while p * 2 ≤ n do
    p := p * 2
  return p

/-- `O(log N)` binary-lifting location of `(itemIdx, intraItemOffsetSub)` for scroll coordinate `ySub`:
    returns the first item spanning `clampedY = min ySub totalSub` together with the exact sub-item
    offset `clampedY - prefixSum itemIdx` (`FenwickHeightSpec.locateItemOffset`). -/
def locate (t : FenwickHeightTree) (ySub : SubPx) : Nat × SubPx := Id.run do
  let n := t.heights.size
  if n == 0 then return (0, 0)
  if ySub ≥ t.totalSub then
    let lastIdx := n - 1
    return (lastIdx, t.heights[lastIdx]!)
  let mut idx : Nat := 0
  let mut rem : SubPx := ySub
  let mut bit : Nat := highestBit n
  while bit > 0 do
    let cand := idx + bit
    if cand ≤ n then
      let subSum := t.tree[cand]!
      if subSum ≤ rem then
        idx := cand
        rem := rem - subSum
    bit := bit / 2
  -- Skip any 0-height collapsed items at the exact boundary so `rem < heights[idx]` whenever possible
  while idx + 1 < n && t.heights[idx]! == 0 do
    idx := idx + 1
  return (idx, rem)

end FenwickHeightTree
end LeanUI.Widgets
