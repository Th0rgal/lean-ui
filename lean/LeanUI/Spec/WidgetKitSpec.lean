import LeanUI.V2Defs
import LeanUI.Spec.EngineV2Spec
import LeanUI.Widgets.Composer
/-!
# WidgetKitSpec — Wave 2 shared widget kit

Virtual-list reanchor, overlay focus and quiet chrome, composer IME over the real
`LeanUI.Widgets.ComposerBuffer`, sidebar flatten, code/diff windows, and the
rich-text span cache.
-/
namespace LeanUI.V2.WidgetSpec

open LeanUI
open LeanUI.V2
open LeanUI.Widgets (ComposerBuffer)

/-! ## Virtual list -/

theorem reanchor_prepend_shifts (s : ScrollAnchor) (delta : Nat) :
    (reanchorScrollOnPrepend s delta).offsetY = s.offsetY + delta ∧
      (reanchorScrollOnPrepend s delta).scrollLimit = s.scrollLimit + delta ∧
      (reanchorScrollOnPrepend s delta).index = s.index := by
  simp [reanchorScrollOnPrepend]

theorem reanchor_prepend_viewport (s : ScrollAnchor) (contentY : Int) (delta : Nat)
    (h : s.anchorViewportY = anchorViewportY contentY s.offsetY) :
    anchorViewportY (contentY + delta) (reanchorScrollOnPrepend s delta).offsetY =
      s.anchorViewportY := by
  simp [reanchorScrollOnPrepend, anchorViewportY] at h ⊢
  omega

theorem reanchor_append_unpinned (s : ScrollAnchor) (delta : Nat) (h : s.pinnedToBottom = false) :
    (reanchorScrollOnAppend s delta).offsetY = s.offsetY ∧
      (reanchorScrollOnAppend s delta).scrollLimit = s.scrollLimit + delta := by
  simp [reanchorScrollOnAppend, h]

theorem reanchor_append_pinned (s : ScrollAnchor) (delta : Nat) (h : s.pinnedToBottom = true) :
    (reanchorScrollOnAppend s delta).offsetY = s.scrollLimit + delta ∧
      (reanchorScrollOnAppend s delta).scrollLimit = s.scrollLimit + delta := by
  simp [reanchorScrollOnAppend, h]

/-- Appending below an unpinned viewport moves no visible row: zero layout jump. -/
theorem reanchor_append_unpinned_viewport (s : ScrollAnchor) (contentY : Int) (delta : Nat)
    (h : s.pinnedToBottom = false) :
    anchorViewportY contentY (reanchorScrollOnAppend s delta).offsetY =
      anchorViewportY contentY s.offsetY := by
  simp [reanchorScrollOnAppend, h]

/-! ## Overlays -/

theorem request_granted_confined (s : FocusState) (id : EntityId) (h : s.admits id = true) :
    FocusState.Confined (s.request id) := by
  intro id' howner
  have heq : (s.request id).owner = some id := by simp [FocusState.request, h]
  cases howner.symm.trans heq
  have htraps : (s.request id).traps = s.traps := by simp [FocusState.request, h]
  show FocusState.admits (s.request id) id = true
  rw [FocusState.admits, htraps]
  exact h

theorem request_refused_keeps (s : FocusState) (id : EntityId)
    (hconf : FocusState.Confined s) (h : s.admits id = false) :
    FocusState.Confined (s.request id) := by
  have heq : s.request id = s := by simp [FocusState.request, h]
  simpa [heq] using hconf

theorem request_refused (s : FocusState) (id : EntityId) (h : s.admits id = false) :
    s.request id = s := by
  simp [FocusState.request, h]

theorem clampPalette_empty (index : Nat) : clampPaletteIndex 0 index = 0 := by
  simp [clampPaletteIndex]

theorem clampPalette_bounds (count index : Nat) (h : 0 < count) :
    clampPaletteIndex count index ≤ count - 1 := by
  unfold clampPaletteIndex
  split
  · omega
  · exact Nat.min_le_right _ _

theorem quiet_focus_border :
    quietFocusChrome.borderWidth = 1 ∧ focusOuterHaloWidth quietFocusChrome = 0 := by
  decide

/-! ## Composer (`LeanUI.Widgets.ComposerBuffer`) -/

/-- The selected range is determined by the two clamped endpoints, independently
of drag direction. With no anchor this reduces to insertion at the caret. -/
theorem insertText_nonempty (buf : ComposerBuffer) (s : String) (hs : s ≠ "") :
    let c := ComposerBuffer.clampCursor buf.text buf.cursorOffset
    let a := ComposerBuffer.clampCursor buf.text (buf.selectionAnchor.getD buf.cursorOffset)
    buf.insertText s =
      { buf.pushUndoSnapshot with
        selectionAnchor := none
        text := String.ofList (buf.text.toList.take (min a c) ++ s.toList ++ buf.text.toList.drop (max a c))
        wheelTop := none, preferredX := none
        cursorOffset := min a c + s.length, imePreeditOffset := min a c + s.length
        imePreeditLen := 0, imePreeditText := "" } := by
  intro c a
  have he : s.isEmpty = false := by simpa [String.isEmpty_iff] using hs
  let r := buf.selectionRange?.getD (c, c)
  change (if s.isEmpty then buf else
    (if s.isEmpty && (r.1 - 0 == min buf.text.length (r.2 + 0)) then buf else
      { buf.pushUndoSnapshot with
        selectionAnchor := none
        text := String.ofList (buf.text.toList.take (r.1 - 0) ++ s.toList ++
          buf.text.toList.drop (min buf.text.length (r.2 + 0)))
        wheelTop := none, preferredX := none
        cursorOffset := r.1 - 0 + s.length, imePreeditOffset := r.1 - 0 + s.length
        imePreeditLen := 0, imePreeditText := "" })) = _
  have hr : r = (min a c, max a c) := by
    unfold r a c ComposerBuffer.selectionRange?
    cases buf.selectionAnchor with
    | none => simp
    | some anchor =>
      simp only [Option.getD_some]
      split
      · next h => simp [beq_iff_eq.mp h]
      · rfl
  have hb : min buf.text.length (max a c) = max a c := by
    simp only [a, c, ComposerBuffer.clampCursor]
    omega
  simp [he, hr, hb]

theorem setPreedit_empty_obs (b : ComposerBuffer) :
    (b.setPreedit "").cursorOffset = b.cursorOffset ∧ (b.setPreedit "").text = b.text ∧
      (b.setPreedit "").undoStack = b.undoStack ∧ (b.setPreedit "").imePreeditText = "" ∨
    (b.setPreedit "").cursorOffset = b.cursorOffset ∧ (b.setPreedit "").text = b.text ∧
      (b.setPreedit "").undoStack = b.undoStack ∧ b.setPreedit "" = b := by
  unfold ComposerBuffer.setPreedit
  dsimp only
  split
  · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  · split
    · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩

theorem ime_cursor_in_range (buf : ComposerBuffer) (commit : String) (hc : commit ≠ "") :
    let next := buf.applyImeBatch 0 0 commit ""
    next.cursorOffset ≤ next.text.length := by
  intro next
  have hnext : next = (buf.insertText commit).setPreedit "" := by
    simp [next, ComposerBuffer.applyImeBatch]
  have hobs : next.cursorOffset = (buf.insertText commit).cursorOffset ∧
      next.text = (buf.insertText commit).text := by
    rw [hnext]
    rcases setPreedit_empty_obs (buf.insertText commit) with h | h
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.1⟩
  rw [hobs.1, hobs.2, insertText_nonempty buf commit hc]
  simp only [String.length_ofList, List.length_append, List.length_take, List.length_drop,
    String.length_toList, ComposerBuffer.clampCursor]
  omega

theorem ime_preedit_recorded (buf : ComposerBuffer) (preedit : String) (hne : preedit ≠ "") :
    (buf.applyImeBatch 0 0 "" preedit).imePreeditText = preedit := by
  have hi : buf.insertText "" = buf := by simp [ComposerBuffer.insertText]
  have hne' : preedit.isEmpty = false := by simpa [String.isEmpty_iff] using hne
  have hb : buf.applyImeBatch 0 0 "" preedit = buf.setPreedit preedit := by
    simp [ComposerBuffer.applyImeBatch, hi]
  rw [hb]
  unfold ComposerBuffer.setPreedit
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [hne']))]
  split
  · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  · rfl

theorem undo_restores_insert (buf : ComposerBuffer) (commit : String) (hc : commit ≠ "") :
    let edited := buf.applyImeBatch 0 0 commit ""
    edited.undo.text = buf.text ∧
      edited.undo.cursorOffset = ComposerBuffer.clampCursor buf.text buf.cursorOffset ∧
      edited.undo.imePreeditText = "" := by
  intro edited
  have hstack : edited.undoStack =
      ({ text := buf.text, cursorOffset := buf.cursorOffset } :: buf.undoStack).take
        (max 1 buf.maxUndoDepth) := by
    have h1 : edited = (buf.insertText commit).setPreedit "" := by
      simp [edited, ComposerBuffer.applyImeBatch]
    have h2 : edited.undoStack = (buf.insertText commit).undoStack := by
      rw [h1]
      rcases setPreedit_empty_obs (buf.insertText commit) with h | h
      · exact h.2.2.1
      · exact h.2.2.1
    rw [h2, insertText_nonempty buf commit hc]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, max 1 buf.maxUndoDepth = k + 1 := ⟨max 1 buf.maxUndoDepth - 1, by omega⟩
  rw [hk, List.take_succ_cons] at hstack
  unfold ComposerBuffer.undo
  rw [hstack]
  exact ⟨rfl, rfl, rfl⟩

theorem undo_empty (buf : ComposerBuffer) (h : buf.undoStack = []) : buf.undo = buf := by
  simp [ComposerBuffer.undo, h]

/-! ## Sidebar -/

theorem toggle_involutive (id : EntityId) (s : ExpandState) :
    toggleExpand id (toggleExpand id s) = s := by
  funext x
  unfold toggleExpand
  by_cases hx : x = id <;> simp [hx]

/-- Toggling one row leaves every other row's expansion untouched. -/
theorem toggle_frame (id x : EntityId) (s : ExpandState) (hx : x ≠ id) :
    toggleExpand id s x = s x := by
  simp [toggleExpand, hx]

/-- DFS flatten is pre-order: the row itself comes first. -/
theorem visible_root_first (s : ExpandState) (id : EntityId) (kids : List SidebarTree) :
    (visibleTreeRows s (.node id kids)).head? = some id := by
  simp [visibleTreeRows]

/-- An expanded row shows every visible row of each child subtree. -/
theorem expanded_shows_subtree (s : ExpandState) (id : EntityId) (kids : List SidebarTree)
    (c : SidebarTree) (hc : c ∈ kids) (h : s id = true) (x : EntityId)
    (hx : x ∈ visibleTreeRows s c) :
    x ∈ visibleTreeRows s (.node id kids) := by
  simp only [visibleTreeRows, h, ite_true, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨c, hc, hx⟩

theorem collapsed_hides_children (id : EntityId) (kids : List SidebarTree) (s : ExpandState)
    (h : s id = false) :
    visibleTreeRows s (.node id kids) = [id] := by
  simp [visibleTreeRows, h]

theorem expanded_includes_child (id child : EntityId) (s : ExpandState) (h : s id = true) :
    child ∈ visibleTreeRows s (.node id [.node child []]) := by
  simp [visibleTreeRows, h]

/-! ## Code and diff windows -/

theorem clampLineSlice_bounds (total start count : Nat) :
    sliceInBounds (clampLineSlice total start count) := by
  show min start total ≤ min total (min start total + count) ∧
      min total (min start total + count) ≤ total
  refine ⟨?_, Nat.min_le_left _ _⟩
  exact Nat.le_min.mpr ⟨Nat.min_le_right start total, Nat.le_add_right (min start total) count⟩

theorem hunks_singleton_monotone (h : DiffHunk) : hunksMonotone [h] := by
  intro a b ha hb
  simp at ha hb
  subst ha
  subst hb
  omega

theorem hunks_sorted_monotone (a b : DiffHunk)
    (ho : a.oldStart ≤ b.oldStart) (hn : a.newStart ≤ b.newStart) :
    hunksMonotone [a, b] := by
  intro x y hx hy
  simp at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

/-! ## Rich-text span cache -/

theorem span_cache_bounded (c : LruCache SpanAdvance) (hash : SpanKey → UInt64)
    (k : SpanKey) (v : SpanAdvance) :
    (c.insert hash k v).entries.length ≤ c.cap :=
  LeanUI.V2.Spec.lru_bounded c hash k v

/-- Span cache soundness: on a collision-free trace of span keys, a hit is the advance
measured for that exact span. -/
theorem span_lookup_agrees (hash : SpanKey → UInt64) (keys : List SpanKey)
    (measure : SpanKey → SpanAdvance) (c : LruCache SpanAdvance) (k : SpanKey) (v : SpanAdvance)
    (hinv : c.TraceInv hash keys measure)
    (hf : CollisionFreeOn hash keys) (hk : k ∈ keys)
    (h : c.lookup hash k = some v) : v = measure k :=
  LeanUI.V2.Spec.lru_lookup_sound hash keys measure c k v hinv hf hk h

end LeanUI.V2.WidgetSpec
