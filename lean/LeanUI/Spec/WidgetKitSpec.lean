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

private def utf8BytesOfList : List Char → Nat
  | [] => 0
  | c :: cs => c.utf8Size + utf8BytesOfList cs

private theorem utf8BytesOfList_append :
    ∀ (l1 l2 : List Char), utf8BytesOfList (l1 ++ l2) = utf8BytesOfList l1 + utf8BytesOfList l2
  | [], _ => by simp [utf8BytesOfList]
  | c :: cs, l2 => by simp [utf8BytesOfList, utf8BytesOfList_append cs l2]; omega

private theorem utf8ByteSize_ofList :
    ∀ (cs : List Char), (String.ofList cs).utf8ByteSize = utf8BytesOfList cs
  | [] => rfl
  | c :: cs => by
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
      utf8ByteSize_ofList cs]
    rfl

private theorem utf8ByteSize_eq_toList (s : String) :
    s.utf8ByteSize = utf8BytesOfList s.toList := by
  conv => lhs; rw [← String.ofList_toList (s := s)]
  exact utf8ByteSize_ofList s.toList

private theorem pos_ne_of_lt {a b : Nat} (h : a < b) : (⟨a⟩ : String.Pos.Raw) ≠ ⟨b⟩ := by
  intro heq
  injection heq with hb
  omega

private theorem utf8GetAux_at :
    ∀ (pre : List Char) (c : Char) (suf : List Char) (base : Nat),
      String.Pos.Raw.utf8GetAux (pre ++ c :: suf) ⟨base⟩ ⟨base + utf8BytesOfList pre⟩ = c
  | [], c, suf, base => by
    simp [utf8BytesOfList, String.Pos.Raw.utf8GetAux]
  | a :: pre, c, suf, base => by
    have hne : (⟨base⟩ : String.Pos.Raw) ≠ ⟨base + (a.utf8Size + utf8BytesOfList pre)⟩ :=
      pos_ne_of_lt (by have := Char.utf8Size_pos a; omega)
    have hadd : (⟨base⟩ : String.Pos.Raw) + a = ⟨base + a.utf8Size⟩ := rfl
    have hassoc : base + (a.utf8Size + utf8BytesOfList pre) =
        (base + a.utf8Size) + utf8BytesOfList pre := by omega
    simp only [List.cons_append, utf8BytesOfList, String.Pos.Raw.utf8GetAux, hne, ↓reduceIte, hadd]
    rw [hassoc]
    exact utf8GetAux_at pre c suf (base + a.utf8Size)

private theorem advancePosByScalarsAux_eq (s : String) :
    ∀ (k : Nat) (pre suf : List Char),
      s.toList = pre ++ suf →
      k ≤ suf.length →
      ComposerBuffer.advancePosByScalarsAux s s.utf8ByteSize ⟨utf8BytesOfList pre⟩ k =
        ⟨utf8BytesOfList (pre ++ suf.take k)⟩
  | 0, pre, suf, _, _ => by simp [ComposerBuffer.advancePosByScalarsAux]
  | k + 1, pre, [], _, hk => by simp at hk
  | k + 1, pre, c :: suf, hs, hk => by
    have hsz : s.utf8ByteSize = utf8BytesOfList pre + (c.utf8Size + utf8BytesOfList suf) := by
      rw [utf8ByteSize_eq_toList, hs, utf8BytesOfList_append]
      rfl
    have hlt : utf8BytesOfList pre < s.utf8ByteSize := by
      have hp := Char.utf8Size_pos c
      omega
    have hget : String.Pos.Raw.get s ⟨utf8BytesOfList pre⟩ = c := by
      unfold String.Pos.Raw.get
      rw [hs]
      simpa using utf8GetAux_at pre c suf 0
    have hnext : (⟨utf8BytesOfList pre⟩ : String.Pos.Raw).next s = ⟨utf8BytesOfList (pre ++ [c])⟩ := by
      unfold String.Pos.Raw.next
      rw [hget]
      have hlen : utf8BytesOfList (pre ++ [c]) = utf8BytesOfList pre + c.utf8Size := by
        rw [utf8BytesOfList_append]; simp [utf8BytesOfList]
      show (⟨utf8BytesOfList pre + c.utf8Size⟩ : String.Pos.Raw) = ⟨utf8BytesOfList (pre ++ [c])⟩
      rw [hlen]
    simp only [ComposerBuffer.advancePosByScalarsAux, hlt, ↓reduceIte, hnext]
    have hs' : s.toList = (pre ++ [c]) ++ suf := by simpa [List.append_assoc] using hs
    have hk' : k ≤ suf.length := by simp at hk; omega
    rw [advancePosByScalarsAux_eq s k (pre ++ [c]) suf hs' hk']
    simp [List.append_assoc]

private theorem extract_go2_prefix :
    ∀ (pre suf : List Char) (base : Nat),
      String.Pos.Raw.extract.go₂ (pre ++ suf) ⟨base⟩ ⟨base + utf8BytesOfList pre⟩ = pre
  | [], suf, base => by
    cases suf with
    | nil => simp [String.Pos.Raw.extract.go₂]
    | cons c cs => simp [utf8BytesOfList, String.Pos.Raw.extract.go₂]
  | a :: pre, suf, base => by
    have hne : (⟨base⟩ : String.Pos.Raw) ≠ ⟨base + (a.utf8Size + utf8BytesOfList pre)⟩ :=
      pos_ne_of_lt (by have := Char.utf8Size_pos a; omega)
    have hadd : (⟨base⟩ : String.Pos.Raw) + a = ⟨base + a.utf8Size⟩ := rfl
    have hassoc : base + (a.utf8Size + utf8BytesOfList pre) =
        (base + a.utf8Size) + utf8BytesOfList pre := by omega
    simp only [List.cons_append, utf8BytesOfList, String.Pos.Raw.extract.go₂, hne, ↓reduceIte, hadd]
    rw [hassoc, extract_go2_prefix pre suf (base + a.utf8Size)]

private theorem extract_go2_all (cs : List Char) (base : Nat) :
    String.Pos.Raw.extract.go₂ cs ⟨base⟩ ⟨base + utf8BytesOfList cs⟩ = cs := by
  simpa using extract_go2_prefix cs [] base

private theorem extract_go1_at :
    ∀ (pre suf : List Char) (base : Nat),
      String.Pos.Raw.extract.go₁ (pre ++ suf) ⟨base⟩ ⟨base + utf8BytesOfList pre⟩
        ⟨base + utf8BytesOfList pre + utf8BytesOfList suf⟩ = suf
  | [], [], base => by simp [String.Pos.Raw.extract.go₁]
  | [], c :: suf, base => by
    simp only [List.nil_append, utf8BytesOfList, Nat.add_zero, String.Pos.Raw.extract.go₁, ↓reduceIte]
    exact extract_go2_all (c :: suf) base
  | a :: pre, suf, base => by
    have hne : (⟨base⟩ : String.Pos.Raw) ≠ ⟨base + a.utf8Size + utf8BytesOfList pre⟩ :=
      pos_ne_of_lt (by have := Char.utf8Size_pos a; omega)
    have hadd : (⟨base⟩ : String.Pos.Raw) + a = ⟨base + a.utf8Size⟩ := rfl
    have ha1 : base + (a.utf8Size + utf8BytesOfList pre) =
        (base + a.utf8Size) + utf8BytesOfList pre := by omega
    simp only [List.cons_append, utf8BytesOfList, String.Pos.Raw.extract.go₁, hadd, ha1, hne, ↓reduceIte]
    exact extract_go1_at pre suf (base + a.utf8Size)

private theorem take_append_take_drop :
    ∀ (cs : List Char) (lo d : Nat), lo ≤ cs.length → cs.take lo ++ (cs.drop lo).take d = cs.take (lo + d)
  | cs, 0, d, _ => by simp
  | [], _ + 1, _, h => by simp at h
  | c :: cs, lo + 1, d, h => by
    have h' : lo ≤ cs.length := by simp at h; omega
    simp [Nat.add_right_comm lo 1 d, take_append_take_drop cs lo d h']

private theorem utf8SpliceScalars_range (t : String) (lo hi : Nat) (s : String)
    (hlo : lo ≤ hi) (hhi : hi ≤ t.length) :
    ComposerBuffer.utf8SpliceScalars t lo hi s =
      String.ofList (t.toList.take lo ++ s.toList ++ t.toList.drop hi) := by
  have hhil : hi ≤ t.toList.length := by simpa [String.length_toList] using hhi
  have hlol : lo ≤ t.toList.length := Nat.le_trans hlo hhil
  have hsplitLo : t.toList = t.toList.take lo ++ t.toList.drop lo := (List.take_append_drop lo t.toList).symm
  have hsplitHi : t.toList = t.toList.take hi ++ t.toList.drop hi := (List.take_append_drop hi t.toList).symm
  have hpLo : ComposerBuffer.bytePosOfScalar t lo = ⟨utf8BytesOfList (t.toList.take lo)⟩ := by
    unfold ComposerBuffer.bytePosOfScalar
    simpa [utf8BytesOfList] using advancePosByScalarsAux_eq t lo [] t.toList (by simp) hlol
  have hpHi : (if hi ≤ lo then ComposerBuffer.bytePosOfScalar t lo
      else ComposerBuffer.advancePosByScalars t (ComposerBuffer.bytePosOfScalar t lo) (hi - lo)) =
      ⟨utf8BytesOfList (t.toList.take hi)⟩ := by
    by_cases hle : hi ≤ lo
    · have heq : hi = lo := Nat.le_antisymm hle hlo
      subst heq
      simp [hpLo]
    · simp only [hle, ↓reduceIte, hpLo, ComposerBuffer.advancePosByScalars]
      have hd : hi - lo ≤ (t.toList.drop lo).length := by simp; omega
      rw [advancePosByScalarsAux_eq t (hi - lo) (t.toList.take lo) (t.toList.drop lo) hsplitLo hd]
      rw [take_append_take_drop t.toList lo (hi - lo) hlol, Nat.add_sub_of_le hlo]
  have hszHi : t.utf8ByteSize = utf8BytesOfList (t.toList.take hi) + utf8BytesOfList (t.toList.drop hi) := by
    rw [utf8ByteSize_eq_toList, ← utf8BytesOfList_append, ← hsplitHi]
  unfold ComposerBuffer.utf8SpliceScalars
  dsimp only
  rw [hpHi, hpLo, String.ext_iff]
  simp only [String.toList_append, String.toList_ofList, List.append_assoc]
  have hleft : (String.Pos.Raw.extract t ⟨0⟩ ⟨utf8BytesOfList (t.toList.take lo)⟩).toList =
      t.toList.take lo := by
    unfold String.Pos.Raw.extract
    cases htk : t.toList.take lo with
    | nil => rfl
    | cons a as =>
      have hpos : ¬ (0 ≥ utf8BytesOfList (a :: as)) := by
        have := Char.utf8Size_pos a; simp [utf8BytesOfList]; omega
      simp only [hpos, ↓reduceIte, String.toList_ofList]
      have ht : t.toList = (a :: as) ++ t.toList.drop lo := by rw [← htk]; exact hsplitLo
      change String.Pos.Raw.extract.go₁ t.toList ⟨0⟩ ⟨0⟩ ⟨utf8BytesOfList (a :: as)⟩ = a :: as
      rw [ht]
      simp only [List.cons_append, String.Pos.Raw.extract.go₁, ↓reduceIte]
      simpa using extract_go2_prefix (a :: as) (t.toList.drop lo) 0
  have hright : (String.Pos.Raw.extract t ⟨utf8BytesOfList (t.toList.take hi)⟩ ⟨t.utf8ByteSize⟩).toList =
      t.toList.drop hi := by
    unfold String.Pos.Raw.extract
    rw [hszHi]
    cases hdp : t.toList.drop hi with
    | nil =>
      have hge : utf8BytesOfList (t.toList.take hi) ≥
          utf8BytesOfList (t.toList.take hi) + utf8BytesOfList [] := by simp [utf8BytesOfList]
      simp only [hge, ↓reduceIte]; rfl
    | cons a as =>
      have hlt : ¬ (utf8BytesOfList (t.toList.take hi) ≥
          utf8BytesOfList (t.toList.take hi) + utf8BytesOfList (a :: as)) := by
        have := Char.utf8Size_pos a; simp [utf8BytesOfList]; omega
      simp only [hlt, ↓reduceIte, String.toList_ofList]
      have ht : t.toList = t.toList.take hi ++ (a :: as) := by rw [← hdp]; exact hsplitHi
      have h0 : (0 : String.Pos.Raw) = ⟨0⟩ := rfl
      rw [h0]
      conv => lhs; arg 1; rw [ht]
      simpa using extract_go1_at (t.toList.take hi) (a :: as) 0
  rw [hleft, hright]

/-- The selected range is determined by the two clamped endpoints, independently of drag direction.
With no anchor this reduces to insertion at the caret; when `normalizeComposerInput s ≠ ""`,
`insertText` splices `norm` over `[min a c, max a c)`, clears `selectionAnchor`, and snapshots undo (`W8-4a`). -/
theorem insertText_nonempty (buf : ComposerBuffer) (s : String)
    (hnorm : ComposerBuffer.normalizeComposerInput s ≠ "") :
    let c := ComposerBuffer.clampCursor buf.text buf.cursorOffset
    let a := ComposerBuffer.clampCursor buf.text (buf.selectionAnchor.getD buf.cursorOffset)
    let norm := ComposerBuffer.normalizeComposerInput s
    buf.insertText s =
      { buf.pushUndoSnapshot with
        selectionAnchor := none
        imeCursorScalar := none
        text := String.ofList (buf.text.toList.take (min a c) ++ norm.toList ++ buf.text.toList.drop (max a c))
        wheelTop := none, preferredX := none
        cursorOffset := min a c + norm.length, imePreeditOffset := min a c + norm.length
        imePreeditLen := 0, imePreeditText := "" } := by
  intro c a norm
  have hneNorm : norm.isEmpty = false := by simpa [norm, String.isEmpty_iff] using hnorm
  let r := buf.selectionRange?.getD (c, c)
  have hr : r = (min a c, max a c) := by
    unfold r a c ComposerBuffer.selectionRange?
    cases buf.selectionAnchor with
    | none => simp
    | some anchor =>
      simp only [Option.getD_some]
      split
      · next h => simp [beq_iff_eq.mp h]
      · rfl
  have hlo : min a c ≤ max a c := by omega
  have hhi : max a c ≤ buf.text.length := by
    simp only [a, c, ComposerBuffer.clampCursor]
    omega
  have hb : min buf.text.length (max a c) = max a c := Nat.min_eq_right hhi
  change (if norm.isEmpty then buf else
    (if norm.isEmpty && (r.1 - 0 == min buf.text.length (r.2 + 0)) then buf else
      { buf.pushUndoSnapshot with
        selectionAnchor := none
        imeCursorScalar := none
        text := ComposerBuffer.utf8SpliceScalars buf.text (r.1 - 0) (min buf.text.length (r.2 + 0)) norm
        wheelTop := none, preferredX := none
        cursorOffset := r.1 - 0 + norm.length, imePreeditOffset := r.1 - 0 + norm.length
        imePreeditLen := 0, imePreeditText := "" })) = _
  simp only [hneNorm, hr, hb, Nat.sub_zero, Nat.add_zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [utf8SpliceScalars_range buf.text (min a c) (max a c) norm hlo hhi]

theorem setPreedit_empty_obs (b : ComposerBuffer) :
    (b.setPreedit "").cursorOffset = b.cursorOffset ∧ (b.setPreedit "").text = b.text ∧
      (b.setPreedit "").undoStack = b.undoStack ∧ (b.setPreedit "").imePreeditText = "" ∨
    (b.setPreedit "").cursorOffset = b.cursorOffset ∧ (b.setPreedit "").text = b.text ∧
      (b.setPreedit "").undoStack = b.undoStack ∧ b.setPreedit "" = b := by
  have he : ComposerBuffer.normalizeComposerInput "" = "" := rfl
  unfold ComposerBuffer.setPreedit
  dsimp only
  rw [he]
  split
  · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  · split
    · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩

theorem ime_cursor_in_range (buf : ComposerBuffer) (commit : String) :
    let next := buf.applyImeBatch 0 0 commit ""
    buf.cursorOffset ≤ buf.text.length →
    next.cursorOffset ≤ next.text.length := by
  intro next hcur
  have hnext : next = (buf.insertText commit).setPreedit "" := by
    simp [next, ComposerBuffer.applyImeBatch]
  have hobs : next.cursorOffset = (buf.insertText commit).cursorOffset ∧
      next.text = (buf.insertText commit).text := by
    rw [hnext]
    rcases setPreedit_empty_obs (buf.insertText commit) with h | h
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.1⟩
  rw [hobs.1, hobs.2]
  by_cases hn : ComposerBuffer.normalizeComposerInput commit = ""
  · have hnoop : buf.insertText commit = buf := by
      unfold ComposerBuffer.insertText
      have hneNorm : (ComposerBuffer.normalizeComposerInput commit).isEmpty = true := by simp [hn]
      simp [hneNorm]
    rw [hnoop]
    exact hcur
  · rw [insertText_nonempty buf commit hn]
    simp only [String.length_ofList, List.length_append, List.length_take, List.length_drop,
      String.length_toList, ComposerBuffer.clampCursor]
    omega

theorem ime_preedit_recorded (buf : ComposerBuffer) (preedit : String)
    (hne : ComposerBuffer.normalizeComposerInput preedit ≠ "") :
    (buf.applyImeBatch 0 0 "" preedit).imePreeditText =
      ComposerBuffer.normalizeComposerInput preedit := by
  have hnorm0 : ComposerBuffer.normalizeComposerInput "" = "" := rfl
  have hi : buf.insertText "" = buf := by simp [ComposerBuffer.insertText, hnorm0]
  let norm := ComposerBuffer.normalizeComposerInput preedit
  have hne' : norm.isEmpty = false := by simpa [norm, String.isEmpty_iff] using hne
  have hb : buf.applyImeBatch 0 0 "" preedit = buf.setPreedit preedit := by
    simp [ComposerBuffer.applyImeBatch, hi]
  rw [hb]
  unfold ComposerBuffer.setPreedit
  dsimp only
  change (if norm.isEmpty && buf.imePreeditText.isEmpty && buf.imeCursorScalar.isNone then buf else _).imePreeditText = norm
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [hne']))]
  split
  · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
  · rfl

theorem undo_restores_insert (buf : ComposerBuffer) (commit : String)
    (hc : ComposerBuffer.normalizeComposerInput commit ≠ "") :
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
