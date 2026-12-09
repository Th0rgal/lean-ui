import Std.Data.HashMap
import Std.Data.TreeMap

/-! Indexed runtime representation of the bounded, hash-keyed LRU in `LeanUI.V2Defs`. -/

namespace LeanUI

structure IndexedLru (β : Type) where
  cap : Nat
  private values : Std.HashMap UInt64 (Nat × β) := {}
  private order : Std.TreeMap Nat UInt64 := {}
  private nextStamp : Nat := 0
  deriving Inhabited

namespace IndexedLru

/-- Most-recent first, for diagnostics and comparison with the list reference. -/
def entries (c : IndexedLru β) : List (UInt64 × β) :=
  c.order.foldl (init := []) fun acc _ h =>
    match c.values[h]? with
    | some (_, value) => (h, value) :: acc
    | none => acc

@[inline] def lookup (c : IndexedLru β) (hash : α → UInt64) (key : α) : Option β :=
  (c.values[hash key]?).map (·.2)

/-- Replace any colliding value and promote the hash. Only the oldest entry can be evicted. -/
def insert (c : IndexedLru β) (hash : α → UInt64) (key : α) (value : β) : IndexedLru β := Id.run do
  let ⟨cap, previousValues, previousOrder, nextStamp⟩ := c
  if cap == 0 then return { cap }
  let h := hash key
  let mut values := previousValues
  let mut order := previousOrder
  if let some (stamp, _) := values[h]? then
    order := order.erase stamp
  values := values.insert h (nextStamp, value)
  order := order.insert nextStamp h
  -- Usually zero or one eviction. Also honor a caller lowering the capacity.
  for _ in [:values.size - cap] do
    if let some (stamp, oldest) := order.minEntry? then
      values := values.erase oldest
      order := order.erase stamp
  return ⟨cap, values, order, nextStamp + 1⟩

def touch (c : IndexedLru β) (hash : α → UInt64) (key : α) : IndexedLru β :=
  let h := hash key
  match c.lookup id h with
  | none => c
  | some value => c.insert id h value

end IndexedLru
end LeanUI
