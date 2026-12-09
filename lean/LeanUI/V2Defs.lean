import LeanUI.Defs
import LeanUI.Kernel
/-!
# LeanUI.V2Defs — pure v2 engine and widget-kit reference

Observable reference functions for the Wave 1 engine (flat-arena flex, dirty-subtree
damage, bounded LRU, draw-call coalescing) and the Wave 2 widget kit (virtual list
reanchor, overlays, sidebar tree, code/diff slices, rich-text span cache).

Geometry, flex, rounding, damage, focus, and collision-freeness are the kernel's:
`LeanUI.Rect`, `LeanUI.FlexItem`, `LeanUI.flexMain`, `LeanUI.flexMainClamped`,
`LeanUI.roundRectOut`, `LeanUI.Damage`, `LeanUI.Damage.add`, `LeanUI.Damage.covers`,
`LeanUI.needsRedraw`, `LeanUI.FocusState`, `LeanUI.CollisionFreeOn`. Composer IME
lives on `LeanUI.Widgets.ComposerBuffer` and is imported only by the widget spec,
so this module stays importable from `Layout`, `Scene`, `Text`, and `Widgets.*`.
-/
namespace LeanUI.V2

open LeanUI

/-! ## Flat arena

Children of a node are the half-open index span `[childBegin, childEnd)`.
`ArenaValid` is the index-bounds obligation: every span lies inside the arena. -/

structure ArenaFlexNode where
  item : FlexItem
  childBegin : Nat
  childEnd : Nat
  deriving DecidableEq, Repr

def ArenaValid (nodes : Array ArenaFlexNode) : Prop :=
  ∀ n, n ∈ nodes → n.childBegin ≤ n.childEnd ∧ n.childEnd ≤ nodes.size

/-- Items of the half-open index span `nodes[b:e]`, read from the flat arena. -/
def arenaSlice (nodes : Array ArenaFlexNode) (beginIdx endIdx : Nat) : List FlexItem :=
  (nodes.extract beginIdx endIdx).toList.map (·.item)

/-- Main sizes of the children of `n`. `none` when the span is not a valid slice. -/
def arenaFlexMain (avail : Nat) (nodes : Array ArenaFlexNode) (n : ArenaFlexNode) : Option (List Nat) :=
  if n.childBegin ≤ n.childEnd ∧ n.childEnd ≤ nodes.size then
    some (LeanUI.flexMain avail (arenaSlice nodes n.childBegin n.childEnd))
  else
    none

/-- Same slice, measured by `LeanUI.flexMainClamped` (max-main freeze, then redistribute). -/
def arenaFlexMainClamped (avail : Nat) (nodes : Array ArenaFlexNode) (n : ArenaFlexNode) :
    Option (List Nat) :=
  if n.childBegin ≤ n.childEnd ∧ n.childEnd ≤ nodes.size then
    some (LeanUI.flexMainClamped avail (arenaSlice nodes n.childBegin n.childEnd))
  else
    none

/-! ## Dirty-subtree damage

A damage node plus the sibling forest that follows it. Not nested, so the
culling recursion inducts on one list. Device rects are `LeanUI.roundRectOut`. -/

inductive DamageTree where
  | leaf (rect : Rect) (dirty : Bool) (rest : List DamageTree)
  | node (flag : Bool) (kids : List DamageTree) (rest : List DamageTree)
  deriving Repr

def subtreeDirty : DamageTree → Bool
  | .leaf _ d rest => d || rest.attach.any (fun ⟨t, _⟩ => subtreeDirty t)
  | .node flag kids rest =>
    flag || kids.attach.any (fun ⟨t, _⟩ => subtreeDirty t) ||
      rest.attach.any (fun ⟨t, _⟩ => subtreeDirty t)
  termination_by t => sizeOf t
  decreasing_by
    all_goals
      simp_wf
      have := List.sizeOf_lt_of_mem ‹_›
      omega

/-- Dirty leaves of this node only. Siblings are a separate forest. -/
def dirtyLeavesHere : DamageTree → List Rect
  | .leaf r d _ => if d then [r] else []
  | .node _ kids _ => kids.attach.flatMap (fun ⟨t, _⟩ => dirtyLeavesHere t)
  termination_by t => sizeOf t
  decreasing_by
    simp_wf
    have := List.sizeOf_lt_of_mem ‹_›
    omega

def unionOf : List Rect → Option Rect
  | [] => none
  | r :: rs =>
    match unionOf rs with
    | none => some r
    | some a => some (Rect.union r a)

def unionOpt : Option Rect → Option Rect → Option Rect
  | none, d => d
  | d, none => d
  | some a, some b => some (Rect.union a b)

def forestSize : List DamageTree → Nat
  | [] => 0
  | .leaf _ _ rest :: sibs => 1 + forestSize rest + forestSize sibs
  | .node _ kids rest :: sibs => 1 + forestSize kids + forestSize rest + forestSize sibs

/-- Outward device rects of dirty leaves. A clean node (`flag = false` and no dirty
descendant) contributes nothing and is not expanded. -/
def dirtyDeviceRects (scale120 : Nat) : List DamageTree → List Rect
  | [] => []
  | .leaf r d rest :: sibs =>
    (if d then [roundRectOut scale120 r] else []) ++ dirtyDeviceRects scale120 rest ++
      dirtyDeviceRects scale120 sibs
  | .node flag kids rest :: sibs =>
    (if flag || kids.any subtreeDirty then dirtyDeviceRects scale120 kids else []) ++
      dirtyDeviceRects scale120 rest ++ dirtyDeviceRects scale120 sibs

/-- Fold dirty device rects with `Damage.add`. Empty outward rects are a no-op. -/
def cullForest (scale120 : Nat) (ts : List DamageTree) : Damage :=
  (dirtyDeviceRects scale120 ts).foldl Damage.add none

def cullSubtreeDamage (scale120 : Nat) (t : DamageTree) : Damage :=
  cullForest scale120 [t]

def allClean : DamageTree → Prop
  | .leaf _ d rest => d = false ∧ ∀ t, t ∈ rest → allClean t
  | .node flag kids rest =>
      flag = false ∧ (∀ t, t ∈ kids → allClean t) ∧ (∀ t, t ∈ rest → allClean t)

theorem allClean_leaf {r : Rect} {d : Bool} {rest : List DamageTree} :
    allClean (.leaf r d rest) ↔ d = false ∧ ∀ t, t ∈ rest → allClean t := by
  simp [allClean]

theorem allClean_node {flag : Bool} {kids rest : List DamageTree} :
    allClean (.node flag kids rest) ↔
      flag = false ∧ (∀ t, t ∈ kids → allClean t) ∧ (∀ t, t ∈ rest → allClean t) := by
  simp [allClean]

/-! ## Bounded LRU keyed by a finite hash -/

structure LruCache (β : Type) where
  entries : List (UInt64 × β) := []
  cap : Nat
  deriving DecidableEq, Repr

namespace LruCache

variable {α β : Type}

def lookup (c : LruCache β) (hash : α → UInt64) (k : α) : Option β :=
  (c.entries.find? (·.1 == hash k)).map (·.2)

def dropHash : List (UInt64 × β) → UInt64 → List (UInt64 × β)
  | [], _ => []
  | (h, v) :: rest, k => if h == k then dropHash rest k else (h, v) :: dropHash rest k

def insert (c : LruCache β) (hash : α → UInt64) (k : α) (v : β) : LruCache β :=
  { c with entries := ((hash k, v) :: dropHash c.entries (hash k)).take c.cap }

/-- A hit promotes the stored value to the front. A miss is a no-op. -/
def touch (c : LruCache β) (hash : α → UInt64) (k : α) : LruCache β :=
  match c.lookup hash k with
  | none => c
  | some v => c.insert hash k v

/-- Trace invariant: every entry is `(hash k', val k')` for some key `k'` of the trace. -/
def TraceInv (c : LruCache β) (hash : α → UInt64) (keys : List α) (val : α → β) : Prop :=
  ∀ e, e ∈ c.entries → ∃ k', k' ∈ keys ∧ e.1 = hash k' ∧ e.2 = val k'

end LruCache

/-! ## Instanced draw batches -/

structure DrawPrim where
  rect : Rect
  pipeline : Nat
  clip : Option Rect
  deriving DecidableEq, Repr, Inhabited

structure DrawBatch where
  pipeline : Nat
  clip : Option Rect
  prims : List DrawPrim
  deriving DecidableEq, Repr, Inhabited

def batchOf (p : DrawPrim) : DrawBatch :=
  { pipeline := p.pipeline, clip := p.clip, prims := [p] }

def compatible (a b : DrawBatch) : Bool :=
  decide (a.pipeline = b.pipeline) && decide (a.clip = b.clip)

def appendPrim (b : DrawBatch) (p : DrawPrim) : DrawBatch :=
  { b with prims := b.prims ++ [p] }

/-- Push `p` onto an already-coalesced batch list, merging with the last batch. -/
def pushPrim (p : DrawPrim) : List DrawBatch → List DrawBatch
  | [] => [batchOf p]
  | b :: bs =>
    if bs = [] then
      if compatible b (batchOf p) then [appendPrim b p] else [b, batchOf p]
    else
      b :: pushPrim p bs

/-- Adjacent prims that share a pipeline and a clip become one batch, in order. -/
def coalesceBatches (ps : List DrawPrim) : List DrawBatch :=
  ps.foldl (fun acc p => pushPrim p acc) []

def rectsDisjoint (a b : Rect) : Prop :=
  a.right ≤ b.x ∨ b.right ≤ a.x ∨ a.bottom ≤ b.y ∨ b.bottom ≤ a.y

def renderedPrims (bs : List DrawBatch) : List DrawPrim := bs.flatMap (·.prims)

/-- Regrouping cannot change a pixel when rects are disjoint or both batches are
unclipped draws of one pipeline. -/
def orderSafe (a b : DrawBatch) : Prop :=
  (∀ p ∈ a.prims, ∀ q ∈ b.prims, rectsDisjoint p.rect q.rect) ∨
    (a.pipeline = b.pipeline ∧ a.clip = none ∧ b.clip = none)

/-! ## Virtual-list scroll anchor -/

structure ScrollAnchor where
  index : Nat
  anchorViewportY : Int
  offsetY : Int
  scrollLimit : Int
  pinnedToBottom : Bool
  deriving DecidableEq, Repr, Inhabited

def reanchorScrollOnPrepend (s : ScrollAnchor) (delta : Nat) : ScrollAnchor :=
  { s with offsetY := s.offsetY + delta, scrollLimit := s.scrollLimit + delta }

def reanchorScrollOnAppend (s : ScrollAnchor) (delta : Nat) : ScrollAnchor :=
  let lim := s.scrollLimit + delta
  { s with scrollLimit := lim, offsetY := if s.pinnedToBottom then lim else s.offsetY }

def anchorViewportY (contentY offsetY : Int) : Int := contentY - offsetY

/-! ## Overlay chrome

Focus admission, request, and `Confined` are `LeanUI.FocusState`. -/

def clampPaletteIndex (count index : Nat) : Nat :=
  if count = 0 then 0 else min index (count - 1)

structure FocusChrome where
  borderWidth : Nat
  outerHaloWidth : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Quiet focus: 1px `--focus-border`, no outer halo. -/
def quietFocusChrome : FocusChrome := { borderWidth := 1, outerHaloWidth := 0 }

def focusOuterHaloWidth (c : FocusChrome) : Nat := c.outerHaloWidth

/-! ## Sidebar -/

inductive SidebarTree where
  | node (id : EntityId) (children : List SidebarTree)
  deriving Repr

abbrev ExpandState := EntityId → Bool

def toggleExpand (id : EntityId) (s : ExpandState) : ExpandState :=
  fun x => if x = id then !s x else s x

def visibleTreeRows (s : ExpandState) : SidebarTree → List EntityId
  | .node id kids =>
    id :: if s id then kids.flatMap (visibleTreeRows s) else []

/-! ## Code and diff windows -/

structure LineSlice where
  startLine : Nat
  endLine : Nat
  totalLines : Nat
  deriving DecidableEq, Repr, Inhabited

def sliceInBounds (w : LineSlice) : Prop :=
  w.startLine ≤ w.endLine ∧ w.endLine ≤ w.totalLines

def clampLineSlice (total start count : Nat) : LineSlice :=
  let s := min start total
  { startLine := s, endLine := min total (s + count), totalLines := total }

structure DiffHunk where
  oldStart : Nat
  newStart : Nat
  oldLen : Nat
  newLen : Nat
  deriving DecidableEq, Repr, Inhabited

def hunksMonotone (hs : List DiffHunk) : Prop :=
  ∀ a b, a ∈ hs → b ∈ hs →
    (a.oldStart ≤ b.oldStart ∧ a.newStart ≤ b.newStart) ∨
    (b.oldStart ≤ a.oldStart ∧ b.newStart ≤ a.newStart)

/-! ## Rich-text span cache -/

structure SpanKey where
  font : Nat
  sizeSub : Nat
  textHash : UInt64
  deriving DecidableEq, Repr, Inhabited

abbrev SpanAdvance := Nat

end LeanUI.V2
