import LeanUI.V2Defs
/-!
# EngineV2Spec — Wave 1

Flat-arena flex equivalence to `LeanUI.flexMain` / `LeanUI.flexMainClamped`,
pointwise dirty-subtree coverage, bounded LRU, and full draw-sequence conservation.
-/
namespace LeanUI.V2.Spec

open LeanUI
open LeanUI.V2

/-! ## Arena flex -/

theorem arenaFlexMain_some (avail : Nat) (nodes : Array ArenaFlexNode) (n : ArenaFlexNode)
    (hv : ArenaValid nodes) (hm : n ∈ nodes) :
    (arenaFlexMain avail nodes n).isSome = true := by
  have h := hv n hm
  simp [arenaFlexMain, h.1, h.2]

/-- The arena slice is the list slice `drop b |>.take (e - b)` of the backing array. -/
theorem arenaSlice_eq_list (nodes : Array ArenaFlexNode) (b e : Nat) :
    arenaSlice nodes b e = ((nodes.toList.drop b).take (e - b)).map (·.item) := by
  simp [arenaSlice, Array.toList_extract, List.extract]

theorem arenaSlice_length (nodes : Array ArenaFlexNode) (b e : Nat) (hb : b ≤ e) (he : e ≤ nodes.size) :
    (arenaSlice nodes b e).length = e - b := by
  rw [arenaSlice_eq_list]
  simp only [List.length_map, List.length_take, List.length_drop, Array.length_toList]
  omega

/-- Index-level slice equivalence: child `i` of the span is arena node `b + i`. -/
theorem arenaSlice_getElem (nodes : Array ArenaFlexNode) (b e i : Nat)
    (hi : i < (arenaSlice nodes b e).length) :
    (arenaSlice nodes b e)[i] = (nodes[b + i]'(by
      rw [arenaSlice_eq_list] at hi
      simp only [List.length_map, List.length_take, List.length_drop, Array.length_toList] at hi
      omega)).item := by
  simp only [arenaSlice_eq_list, List.getElem_map, List.getElem_take, List.getElem_drop,
    Array.getElem_toList]

/-- Observational equivalence: a valid child span is `LeanUI.flexMain` of that slice. -/
theorem arenaFlexMain_equiv (avail : Nat) (nodes : Array ArenaFlexNode) (n : ArenaFlexNode)
    (hv : ArenaValid nodes) (hm : n ∈ nodes) :
    arenaFlexMain avail nodes n =
      some (LeanUI.flexMain avail (arenaSlice nodes n.childBegin n.childEnd)) := by
  have h := hv n hm
  simp [arenaFlexMain, h.1, h.2]

/-- The clamped arena line is `LeanUI.flexMainClamped` of the same slice. -/
theorem arenaFlexMainClamped_equiv (avail : Nat) (nodes : Array ArenaFlexNode) (n : ArenaFlexNode)
    (hv : ArenaValid nodes) (hm : n ∈ nodes) :
    arenaFlexMainClamped avail nodes n =
      some (LeanUI.flexMainClamped avail (arenaSlice nodes n.childBegin n.childEnd)) := by
  have h := hv n hm
  simp [arenaFlexMainClamped, h.1, h.2]

private theorem distribute_length (free total acc : Nat) (gs : List Nat) :
    (distribute free total acc gs).length = gs.length := by
  induction gs generalizing acc with
  | nil => simp [distribute]
  | cons g gs ih => simp [distribute, ih]

/-- One main size per child in the span. -/
theorem arenaFlexMain_length (avail : Nat) (nodes : Array ArenaFlexNode) (n : ArenaFlexNode)
    (out : List Nat) (hv : ArenaValid nodes) (hm : n ∈ nodes)
    (h : arenaFlexMain avail nodes n = some out) :
    out.length = n.childEnd - n.childBegin := by
  have hb := hv n hm
  rw [arenaFlexMain_equiv avail nodes n hv hm] at h
  cases h
  rw [← arenaSlice_length nodes n.childBegin n.childEnd hb.1 hb.2]
  unfold LeanUI.flexMain
  simp only [List.length_map, List.length_zip, distribute_length]
  omega

/-- A span past the arena is refused: no out-of-range read. -/
theorem arenaFlexMain_rejects (avail : Nat) (nodes : Array ArenaFlexNode) (n : ArenaFlexNode)
    (h : nodes.size < n.childEnd) :
    arenaFlexMain avail nodes n = none := by
  simp [arenaFlexMain]
  omega

/-- The two arena measures genuinely differ: with free space 20 and two grow-1 children,
one capped at 5, `flexMain` leaves the freed 5px unused (`[5, 10]`) while
`flexMainClamped` redistributes it to the uncapped sibling (`[5, 15]`). -/
theorem arenaFlexMain_clamped_redistributes :
    let cap5 : FlexItem := { basis := 0, grow := 1, minMain := 0, maxMain := 5 }
    let cap100 : FlexItem := { basis := 0, grow := 1, minMain := 0, maxMain := 100 }
    let nodes : Array ArenaFlexNode :=
      #[{ item := cap5, childBegin := 0, childEnd := 0 },
        { item := cap100, childBegin := 0, childEnd := 0 },
        { item := cap100, childBegin := 0, childEnd := 2 }]
    let parent : ArenaFlexNode := { item := cap100, childBegin := 0, childEnd := 2 }
    arenaFlexMain 20 nodes parent = some [5, 10] ∧
      arenaFlexMainClamped 20 nodes parent = some [5, 15] := by
  decide

/-! ## Dirty subtrees -/

private theorem contains_iff (r : Rect) (px py : Int) :
    r.contains px py = true ↔ r.x ≤ px ∧ px < r.x + r.w ∧ r.y ≤ py ∧ py < r.y + r.h := by
  unfold Rect.contains Rect.right Rect.bottom
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    simp [h1, h2, h3, h4]

private theorem union_contains_left (a b : Rect) (px py : Int) (h : a.contains px py = true) :
    (Rect.union a b).contains px py = true := by
  rw [contains_iff] at h ⊢
  simp only [Rect.union, Rect.right, Rect.bottom] at *
  omega

theorem dirty_leaf_emitted (scale120 : Nat) (r : Rect) (rest sibs : List DamageTree) :
    roundRectOut scale120 r ∈ dirtyDeviceRects scale120 (.leaf r true rest :: sibs) := by
  simp [dirtyDeviceRects]

theorem cull_singleton_dirty (scale120 : Nat) (r : Rect) (hne : (roundRectOut scale120 r).isEmpty = false) :
    cullSubtreeDamage scale120 (.leaf r true []) = some (roundRectOut scale120 r) := by
  simp [cullSubtreeDamage, cullForest, dirtyDeviceRects, Damage.add, hne]

theorem cull_clean_leaf_none (scale120 : Nat) (r : Rect) :
    cullSubtreeDamage scale120 (.leaf r false []) = none := by
  simp [cullSubtreeDamage, cullForest, dirtyDeviceRects]

theorem dirty_clean_node (scale120 : Nat) (kids rest : List DamageTree)
    (hk : kids.any subtreeDirty = false) :
    dirtyDeviceRects scale120 [.node false kids rest] =
      dirtyDeviceRects scale120 rest := by
  simp [dirtyDeviceRects, hk]

private theorem clean_not_dirty : ∀ t : DamageTree, allClean t → subtreeDirty t = false
  | .leaf _ d sibs, h => by
      have h' : d = false ∧ ∀ u, u ∈ sibs → allClean u := by simpa [allClean] using h
      simp only [subtreeDirty, h'.1, Bool.false_or, List.any_eq_false, Bool.not_eq_true]
      intro u _
      exact clean_not_dirty u.val (h'.2 u.val u.property)
  | .node flag kids sibs, h => by
      have h' : flag = false ∧ (∀ u, u ∈ kids → allClean u) ∧ (∀ u, u ∈ sibs → allClean u) := by
        simpa [allClean] using h
      have hkids : kids.attach.any (fun ⟨t, _⟩ => subtreeDirty t) = false := by
        simp only [List.any_eq_false, Bool.not_eq_true]
        intro u _
        simpa [Bool.not_eq_true] using clean_not_dirty u.val (h'.2.1 u.val u.property)
      have hsibs : sibs.attach.any (fun ⟨t, _⟩ => subtreeDirty t) = false := by
        simp only [List.any_eq_false, Bool.not_eq_true]
        intro u _
        simpa [Bool.not_eq_true] using clean_not_dirty u.val (h'.2.2 u.val u.property)
      simp [subtreeDirty, h'.1, hkids, hsibs]
  termination_by t => sizeOf t
  decreasing_by
    all_goals
      simp_wf
      have := List.sizeOf_lt_of_mem u.property
      omega

theorem dirty_all_clean : ∀ ts : List DamageTree,
    (∀ t, t ∈ ts → allClean t) → dirtyDeviceRects scale120 ts = []
  | [], _ => by simp [dirtyDeviceRects]
  | .leaf r d sibs :: rest, h => by
      have hnode : d = false ∧ ∀ u, u ∈ sibs → allClean u := by
        simpa [allClean] using h (.leaf r d sibs) List.mem_cons_self
      have hrest : ∀ u, u ∈ rest → allClean u := fun u hu => h u (List.mem_cons_of_mem _ hu)
      simp [dirtyDeviceRects, hnode.1, dirty_all_clean sibs hnode.2, dirty_all_clean rest hrest]
  | .node flag kids sibs :: rest, h => by
      have hnode :
          flag = false ∧ (∀ u, u ∈ kids → allClean u) ∧ (∀ u, u ∈ sibs → allClean u) := by
        simpa [allClean] using h (.node flag kids sibs) List.mem_cons_self
      have hany : kids.any subtreeDirty = false := by
        simp only [List.any_eq_false]
        intro u hu
        simpa [Bool.not_eq_true] using clean_not_dirty u (hnode.2.1 u hu)
      have hrest : ∀ u, u ∈ rest → allClean u := fun u hu => h u (List.mem_cons_of_mem _ hu)
      simp [dirtyDeviceRects, hnode.1, hany, dirty_all_clean sibs hnode.2.2, dirty_all_clean rest hrest]

theorem allClean_no_redraw (scale120 : Nat) (t : DamageTree) (h : allClean t) :
    needsRedraw (cullSubtreeDamage scale120 t) = false := by
  have hempty : dirtyDeviceRects scale120 [t] = [] :=
    dirty_all_clean [t] (fun u hu => by simp at hu; subst hu; exact h)
  simp [needsRedraw, cullSubtreeDamage, cullForest, hempty]

/-- Adding one rect never drops a pixel already covered. -/
private theorem add_mono (d : Damage) (b : Rect) (px py : Int)
    (hd : Damage.covers d px py = true) :
    Damage.covers (Damage.add d b) px py = true := by
  cases d with
  | none => simp [Damage.covers] at hd
  | some box =>
    cases hb : b.isEmpty
    · rw [show Damage.add (some box) b = some (Rect.union box b) by simp [Damage.add, hb]]
      exact union_contains_left box b px py hd
    · rw [show Damage.add (some box) b = some box by simp [Damage.add, hb]]
      exact hd

/-- A point of `b` is covered after `Damage.add d b`. -/
private theorem add_sound (d : Damage) (b : Rect) (px py : Int)
    (hc : b.contains px py = true) :
    Damage.covers (Damage.add d b) px py = true := by
  have hne : b.isEmpty = false := by
    have h' := (contains_iff b px py).1 hc
    simp only [Rect.isEmpty, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  cases d with
  | none =>
    rw [show Damage.add none b = some b by simp [Damage.add, hne]]
    simpa [Damage.covers] using hc
  | some box =>
    rw [show Damage.add (some box) b = some (Rect.union box b) by simp [Damage.add, hne]]
    simp only [Damage.covers]
    rw [contains_iff]
    rw [contains_iff] at hc
    simp only [Rect.union, Rect.right, Rect.bottom]
    omega

/-- Folding more rects never drops a pixel already covered. -/
private theorem foldl_add_mono : ∀ (rest : List Rect) (d : Damage) (px py : Int),
    Damage.covers d px py = true →
      Damage.covers (rest.foldl Damage.add d) px py = true
  | [], _, _, _, hd => hd
  | b :: bs, d, px, py, hd => by
      rw [List.foldl_cons]
      exact foldl_add_mono bs (Damage.add d b) px py (add_mono d b px py hd)

/-- Folding `Damage.add` from any seed covers every point of every rect in the list. -/
private theorem foldl_add_covers : ∀ (rects : List Rect) (d : Damage) (r : Rect) (px py : Int),
    r ∈ rects → r.contains px py = true →
      Damage.covers (rects.foldl Damage.add d) px py = true
  | [], _, _, _, _, hm, _ => nomatch hm
  | head :: rest, d, r, px, py, hm, hc => by
      rw [List.foldl_cons]
      cases List.mem_cons.mp hm with
      | inl heq =>
        subst heq
        exact foldl_add_mono rest (Damage.add d r) px py (add_sound d r px py hc)
      | inr hrest =>
        exact foldl_add_covers rest (Damage.add d head) r px py hrest hc

/-- Pointwise pixel coverage: a device pixel inside any emitted dirty rect is covered
by `cullSubtreeDamage`. -/
theorem cullSubtreeDamage_covers_px (scale120 : Nat) (t : DamageTree) (r : Rect) (px py : Int)
    (hm : r ∈ dirtyDeviceRects scale120 [t]) (hc : r.contains px py = true) :
    Damage.covers (cullSubtreeDamage scale120 t) px py = true := by
  unfold cullSubtreeDamage cullForest
  exact foldl_add_covers (dirtyDeviceRects scale120 [t]) none r px py hm hc

/-- A dirty root leaf: every device pixel of its outward rect is covered. -/
theorem cull_dirty_root_covers (scale120 : Nat) (r : Rect) (rest : List DamageTree) (px py : Int)
    (hc : (roundRectOut scale120 r).contains px py = true) :
    Damage.covers (cullSubtreeDamage scale120 (.leaf r true rest)) px py = true :=
  cullSubtreeDamage_covers_px scale120 _ _ px py (dirty_leaf_emitted scale120 r rest []) hc

theorem cull_covers_via_union (box leaf : Rect) (h : ∀ px py, leaf.contains px py = true → box.contains px py = true) :
    ∀ px py, leaf.contains px py = true → (Rect.union box leaf).contains px py = true :=
  fun px py hp => union_contains_left box leaf px py (h px py hp)

/-! ## Bounded LRU -/

private theorem mem_dropHash {β : Type} :
    ∀ (es : List (UInt64 × β)) (k : UInt64) (e : UInt64 × β),
      e ∈ LruCache.dropHash es k → e ∈ es
  | [], _, _, h => by simp [LruCache.dropHash] at h
  | (h0, v0) :: rest, k, e, hm => by
    unfold LruCache.dropHash at hm
    split at hm
    · exact List.mem_cons_of_mem _ (mem_dropHash rest k e hm)
    · cases List.mem_cons.mp hm with
      | inl h => exact h ▸ List.mem_cons_self
      | inr h => exact List.mem_cons_of_mem _ (mem_dropHash rest k e h)

/-- Every entry after `insert` is the new pair or an old entry. -/
theorem lru_insert_entries {α β : Type} (c : LruCache β) (hash : α → UInt64) (k : α) (v : β)
    (e : UInt64 × β) (he : e ∈ (c.insert hash k v).entries) :
    e = (hash k, v) ∨ e ∈ c.entries := by
  unfold LruCache.insert at he
  cases List.mem_cons.mp (List.mem_of_mem_take he) with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (mem_dropHash _ _ _ h)

/-- An empty cache satisfies the trace invariant for any trace. -/
theorem lru_empty_inv {α β : Type} (hash : α → UInt64) (keys : List α) (val : α → β) (cap : Nat) :
    (LruCache.mk [] cap : LruCache β).TraceInv hash keys val := by
  intro e he
  cases he

/-- `insert` of a trace key with its own value keeps the trace invariant. -/
theorem lru_insert_preserves {α β : Type} (hash : α → UInt64) (keys : List α) (val : α → β)
    (c : LruCache β) (k : α) (hk : k ∈ keys) (hinv : c.TraceInv hash keys val) :
    (c.insert hash k (val k)).TraceInv hash keys val := by
  intro e he
  cases lru_insert_entries c hash k (val k) e he with
  | inl h => exact ⟨k, hk, by rw [h], by rw [h]⟩
  | inr h => exact hinv e h

/-- Lookup soundness under per-trace `CollisionFreeOn`: a hit returns the value of
the queried key, not of a colliding one. -/
theorem lru_lookup_sound {α β : Type} (hash : α → UInt64) (keys : List α) (val : α → β)
    (c : LruCache β) (k : α) (v : β) (hinv : c.TraceInv hash keys val)
    (hf : CollisionFreeOn hash keys) (hk : k ∈ keys)
    (h : c.lookup hash k = some v) : v = val k := by
  unfold LruCache.lookup at h
  cases hfind : c.entries.find? (·.1 == hash k) with
  | none => simp [hfind] at h
  | some e =>
    rw [hfind] at h
    have hv : e.2 = v := by simpa using h
    have hpred : (e.1 == hash k) = true :=
      List.find?_some (p := fun x : UInt64 × β => x.1 == hash k) hfind
    obtain ⟨k', hk', h1, h2⟩ := hinv e (List.mem_of_find?_eq_some hfind)
    have heq : hash k' = hash k := by rw [← h1]; simpa using hpred
    rw [← hv, h2, hf k' hk' k hk heq]

/-- Countermodel: drop `CollisionFreeOn` and a constant hash serves key `0`'s value for key `1`. -/
theorem lru_lookup_collision_negWitness :
    let hash : Nat → UInt64 := fun _ => 0
    let c : LruCache Nat := LruCache.insert { cap := 4 } hash 0 (0 : Nat)
    c.lookup hash 1 = some 0 ∧ (0 : Nat) ≠ 1 ∧ ¬ CollisionFreeOn hash [0, 1] := by
  refine ⟨by decide, by decide, ?_⟩
  intro hf
  exact absurd (hf 0 (by simp) 1 (by simp) rfl) (by decide)

theorem lru_bounded {α β : Type} (c : LruCache β) (hash : α → UInt64) (k : α) (v : β) :
    (c.insert hash k v).entries.length ≤ c.cap := by
  unfold LruCache.insert
  exact List.length_take_le c.cap _

theorem lru_touch_hit {α β : Type} (hash : α → UInt64) (k : α) (v : β) (cap : Nat)
    (hcap : 0 < cap) :
    let c : LruCache β := { entries := [(hash k, v)], cap := cap }
    c.lookup hash k = some v ∧ (c.touch hash k).lookup hash k = some v ∧
      (c.touch hash k).entries.length ≤ cap := by
  simp [LruCache.lookup, LruCache.touch, LruCache.insert, LruCache.dropHash]
  cases cap with
  | zero => omega
  | succ n => simp [List.take_succ_cons]

/-! ## Draw-call coalescing -/

theorem renderedPrims_pushPrim (p : DrawPrim) (bs : List DrawBatch) :
    renderedPrims (pushPrim p bs) = renderedPrims bs ++ [p] := by
  induction bs with
  | nil => simp [pushPrim, renderedPrims, batchOf]
  | cons b bs ih =>
    cases bs with
    | nil =>
      unfold pushPrim
      by_cases h : compatible b (batchOf p) = true
      · simp [h, appendPrim, renderedPrims]
      · rw [show compatible b (batchOf p) = false from Bool.eq_false_iff.mpr h]
        simp [renderedPrims, batchOf]
    | cons b' bs' =>
      have hstep : pushPrim p (b :: b' :: bs') = b :: pushPrim p (b' :: bs') := by
        simp [pushPrim]
      rw [hstep]
      simp only [renderedPrims, List.flatMap_cons] at ih ⊢
      rw [ih]
      simp only [List.append_assoc]

theorem coalesceBatches_preserves_order (ps : List DrawPrim) :
    renderedPrims (coalesceBatches ps) = ps := by
  unfold coalesceBatches
  suffices ∀ acc, renderedPrims (ps.foldl (fun acc p => pushPrim p acc) acc) =
      renderedPrims acc ++ ps by
    simpa [renderedPrims] using this []
  intro acc
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, renderedPrims_pushPrim, List.append_assoc]
    simp

theorem pushPrim_empty (p : DrawPrim) :
    renderedPrims (pushPrim p []) = [p] :=
  renderedPrims_pushPrim p []

theorem pushPrim_merge (b : DrawBatch) (p : DrawPrim) (h : compatible b (batchOf p) = true) :
    renderedPrims (pushPrim p [b]) = b.prims ++ [p] := by
  simp [pushPrim, appendPrim, renderedPrims, h]

theorem pushPrim_split (b : DrawBatch) (p : DrawPrim) (h : compatible b (batchOf p) = false) :
    pushPrim p [b] = [b, batchOf p] := by
  unfold pushPrim
  simp [h]

theorem coalesce_nil : coalesceBatches [] = [] := by
  simp [coalesceBatches]

theorem coalesce_singleton (p : DrawPrim) :
    renderedPrims (coalesceBatches [p]) = [p] :=
  coalesceBatches_preserves_order [p]

theorem coalesce_order_safe (a b : DrawBatch) (h : orderSafe a b) :
    renderedPrims [a, b] = a.prims ++ b.prims ∧ orderSafe a b := by
  exact ⟨by simp [renderedPrims], h⟩

theorem compatible_agree (a b : DrawBatch) (h : compatible a b = true) :
    a.pipeline = b.pipeline ∧ a.clip = b.clip := by
  unfold compatible at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem coalesce_same_pipeline (p q : DrawPrim) (hp : p.pipeline = q.pipeline) (hc : p.clip = q.clip) :
    compatible (batchOf p) (batchOf q) = true := by
  simp [batchOf, compatible, hp, hc]

/-! ## Damage-tree cleanliness

Kept here, not in `V2Defs`: `turbo-lean`'s kernel gate refuses any theorem shard in a module that
also declares a nested inductive such as `DamageTree`. -/

theorem allClean_leaf {r : Rect} {d : Bool} {rest : List DamageTree} :
    allClean (.leaf r d rest) ↔ d = false ∧ ∀ t, t ∈ rest → allClean t := by
  simp [allClean]

theorem allClean_node {flag : Bool} {kids rest : List DamageTree} :
    allClean (.node flag kids rest) ↔
      flag = false ∧ (∀ t, t ∈ kids → allClean t) ∧ (∀ t, t ∈ rest → allClean t) := by
  simp [allClean]

end LeanUI.V2.Spec
