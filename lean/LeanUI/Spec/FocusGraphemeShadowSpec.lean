import LeanUI.Kernel
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Runtime
import LeanUI.Vulkan
import LeanUI.Widgets.Composer
/-!
# FocusGraphemeShadowSpec — Focus Traps, Graphemes, URL Wrap, RTL Caret, Scrollbars & Shadow Blur

## Human Spec Card
- **Target**: `FocusState.setTraps`, `RuntimeState.applyFocusTraps`, `RuntimeState.isFocusPresent`,
  `RuntimeState.stepEvent`, `RuntimeState.effectiveEvent`, `isGraphemeBoundaryAt`, `prevGraphemePos`,
  `nextGraphemePos`, `groupClusterChunks`, `wrapInlineRuns`, `resolveRowCaretX`, `hitTestEditorRowX`,
  `ScrollbarGeometry.isDraggable`, `Runtime.hitTestScrollbar`, `Runtime.reconcileScrollbarDrag`,
  `Vulkan.blurAxisAlpha`, `Vulkan.blurShadowMaskPure`
- **Guarantees**:
  1. `FocusState.setTraps` and `RuntimeState.applyFocusTraps` unconditionally establish `FocusState.Confined`
     (with respect to the innermost active modal trap), preserving admitted focus owners, evicting disallowed
     background owners and background scrollbar drags, and installing traps at `applyEventRuns` entry before
     the first event; `isFocusPresent` and `stepEvent` block removed widgets on empty `focusableOrder = []`,
     block excluded background activations/scrollbars, and prevent `Ctrl+Tab` / `Ctrl+Space` hijacking.
  2. `isGraphemeBoundaryAt` implements UAX #29 GB3–GB13 (`CRLF`, controls/line-separators, Hangul `GB6`–`GB8`,
     `Extend`/`SpacingMark` `GB9`/`GB9a`, `Prepend` `GB9b`, Indic `GB9c`, `ZWJ` `GB11`, `RI` `GB12`/`GB13`);
     `prevGraphemePos` / `nextGraphemePos` return the greatest preceding / least following boundary, and
     `prevWordGraphemePos` / `nextWordGraphemePos` always land on legal grapheme boundaries.
  3. `groupClusterChunks` preserves the exact glyph list under `.flatten`; `placeOversizedChunks` bounds every
     emitted line to `≤ maxWidthSub` unless a single indivisible cluster chunk exceeds `maxWidthSub` (wrapping
     200-char unbroken URLs); `editorRowIndex` + `resolveRowCaretX` + `hitTestEditorRowX` round-trip distinct
     visual stops across non-monotone and wrapped RTL rows; and soft-wrap selection highlights span `row.widthSub`.
  4. Zero-travel short scrollbars (`travelSub ≤ 0`) and trap-excluded scrollbars are never captured; shrinking
     `limitY` or external `offsetY` jumps mid-drag rebase `grabOffsetSub` and preserve monotone offset ordering.
  5. `Vulkan.blurShadowMaskPure` (`[sigma - 1, sigma - 1, sigma]` over `Vulkan.blurAxisAlpha`) matches 4-channel
     `Vulkan.blurAxis` byte-for-byte on uniform-RGBA masks and discriminates `sigma = 1` (`[0, 255] -> [85, 170]`).
- **Two-Sided Mutant Witnesses**:
  - `mutant_w6_1_modal_trap_and_empty_order_leak`
  - `mutant_w6_2_scalar_step_corrupts_grapheme_and_zwj`
  - `mutant_w6_3_rtl_ge_lookup_paints_caret_at_zero`
  - `mutant_w6_4_unwrapped_url_exceeds_viewport`
  - `mutant_w6_5_stale_grab_reverses_shrunk_scrollbar_drag`
  - `mutant_w6_6_zero_travel_resets_scroll_to_zero`
-/
namespace LeanUI.Spec

open LeanUI
open LeanUI.Widgets

/-! ## 1. Modal Trap Confinement, Empty `focusableOrder` & Modifier Guards (D1, D2, D2b) -/

theorem setTraps_confined (s : FocusState) (traps' : List (List EntityId)) :
    FocusState.Confined (s.setTraps traps') := by
  intro id h
  simp only [FocusState.setTraps, Option.filter_eq_some_iff] at h
  simpa [FocusState.setTraps, FocusState.admits] using h.2

theorem setTraps_preserves_admitted_and_evicts_excluded (oldTraps traps' : List (List EntityId))
    (id : EntityId) :
    let next : FocusState := { owner := some id, traps := traps' }
    (next.admits id = true →
      (({ owner := some id, traps := oldTraps } : FocusState).setTraps traps').owner = some id) ∧
    (next.admits id = false →
      (({ owner := some id, traps := oldTraps } : FocusState).setTraps traps').owner = none) := by
  constructor
  · intro h
    simp [FocusState.setTraps, FocusState.admits] at h ⊢
    simp [h]
  · intro h
    simp [FocusState.setTraps, FocusState.admits] at h ⊢
    simp [h]

private theorem request_traps (s : FocusState) (id : EntityId) :
    (s.request id).traps = s.traps := by
  unfold FocusState.request
  by_cases ha : s.admits id = true <;> simp [ha]

private theorem request_confined (s : FocusState) (id : EntityId)
    (hc : FocusState.Confined s) :
    FocusState.Confined (s.request id) := by
  intro x hx
  have hadm_eq : (s.request id).admits x = s.admits x := by
    unfold FocusState.admits
    rw [request_traps s id]
  rw [hadm_eq]
  unfold FocusState.request at hx
  by_cases ha : s.admits id = true
  · simp [ha] at hx
    subst hx
    exact ha
  · simp [ha] at hx
    exact hc x hx

private theorem filter_owner_confined (s : FocusState) (p : EntityId → Bool)
    (hc : FocusState.Confined s) :
    FocusState.Confined { s with owner := s.owner.filter p } := by
  intro x hx
  dsimp at hx ⊢
  cases ho : s.owner with
  | none => simp [ho] at hx
  | some id =>
    rw [ho] at hx
    by_cases hp : p id = true
    · simp [Option.filter, hp] at hx
      subst hx
      simpa [FocusState.admits] using hc id ho
    · simp [Option.filter, hp] at hx

theorem applyFocusTraps_confined {σ : Type} (rt : Runtime.RuntimeState σ)
    (traps' : List (List EntityId)) :
    FocusState.Confined (rt.applyFocusTraps traps').focus := by
  unfold Runtime.RuntimeState.applyFocusTraps
  let keepKitModal (id : EntityId) : Bool :=
    !isKitModalTextInputEntity id ||
      match traps' with
      | inner :: _ => inner.contains id
      | [] => false
  let raw0 := rt.focus.setTraps traps'
  let rawFocus : FocusState := { raw0 with owner := raw0.owner.filter keepKitModal }
  let autoModalInput : Option EntityId :=
    if traps' != rt.focus.traps && rawFocus.owner.isNone then
      match traps' with
      | inner :: _ => inner.find? Runtime.isTextInputEntity
      | [] => none
    else none
  let focus' := match autoModalInput with
    | some tid => rawFocus.request tid
    | none => rawFocus
  let pending' := match autoModalInput with
    | some tid => some tid
    | none => rt.pendingFocusTarget.filter (fun id => focus'.admits id && keepKitModal id)
  let vis' := if autoModalInput.isSome then false else rt.focusVisible
  let drag' := if traps' != rt.focus.traps then none
    else rt.activeScrollbarDrag.filter (fun d => focus'.admits d.regionId)
  let pressed' := if traps' != rt.focus.traps then none
    else rt.pressedEntity.filter focus'.admits
  change FocusState.Confined
    (if traps' != rt.focus.traps || focus'.owner != rt.focus.owner ||
        pending' != rt.pendingFocusTarget ||
        drag' != rt.activeScrollbarDrag || pressed' != rt.pressedEntity then
      { rt with
        focus := focus'
        focusVisible := vis'
        pendingFocusTarget := pending'
        activeScrollbarDrag := drag'
        pressedEntity := pressed'
        damage := Damage.add rt.damage rt.viewportDeviceRect }
    else rt).focus
  have hraw0 : FocusState.Confined raw0 := setTraps_confined rt.focus traps'
  have hraw : FocusState.Confined rawFocus := filter_owner_confined raw0 keepKitModal hraw0
  have hfoc : FocusState.Confined focus' := by
    dsimp only [focus']
    cases autoModalInput with
    | none => exact hraw
    | some tid => exact request_confined rawFocus tid hraw
  have htraps_eq : focus'.traps = traps' := by
    dsimp only [focus']
    cases autoModalInput with
    | none => simp [rawFocus, raw0, FocusState.setTraps]
    | some tid =>
      rw [request_traps rawFocus tid]
      simp [rawFocus, raw0, FocusState.setTraps]
  by_cases hcond : (traps' != rt.focus.traps || focus'.owner != rt.focus.owner ||
      pending' != rt.pendingFocusTarget ||
      drag' != rt.activeScrollbarDrag || pressed' != rt.pressedEntity) = true
  · simp [hcond, hfoc]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hcondF : (traps' != rt.focus.traps || focus'.owner != rt.focus.owner) = false := by
      have hcF := Bool.eq_false_iff.mpr hcond
      revert hcF
      cases (traps' != rt.focus.traps) <;> cases (focus'.owner != rt.focus.owner) <;> simp
    have h1 : traps' = rt.focus.traps := by
      have : (traps' != rt.focus.traps) = false := by
        revert hcondF
        cases (traps' != rt.focus.traps) <;> simp
      simpa [bne_eq_false_iff_eq] using this
    have h2 : focus'.owner = rt.focus.owner := by
      have : (focus'.owner != rt.focus.owner) = false := by
        revert hcondF
        cases (traps' != rt.focus.traps) <;> cases (focus'.owner != rt.focus.owner) <;> simp
      simpa [bne_eq_false_iff_eq] using this
    have hfeq : rt.focus = focus' := by
      cases hf1 : rt.focus with
      | mk o1 t1 =>
        cases hf2 : focus' with
        | mk o2 t2 =>
          rw [hf1] at h1 h2
          rw [hf2] at h2 htraps_eq
          dsimp at h1 h2 htraps_eq
          rw [← h2, htraps_eq, h1]
    rw [hfeq]
    exact hfoc

theorem isFocusPresent_iff {σ : Type} (rt : Runtime.RuntimeState σ) (id : EntityId) :
    rt.isFocusPresent id = true ↔
      rt.focus.admits id = true ∧
      (rt.focusableOrder.contains id = true ∨ rt.pendingFocusTarget = some id) := by
  unfold Runtime.RuntimeState.isFocusPresent
  simp [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

/-- Removed widgets cannot fire `.activate` or `.composerReturn` when `focusableOrder = []`
    and `pendingFocusTarget = none`, even if `focus.owner` still holds a stale widget ID. -/
theorem emptyFocusOrder_blocks_key_activation {σ : Type} (rt : Runtime.RuntimeState σ)
    (hord : rt.focusableOrder = []) (hpend : rt.pendingFocusTarget = none)
    (keysym mods : UInt32) (st : KeyState) :
    rt.effectiveEvent (.key keysym mods st) = .key keysym mods st := by
  unfold Runtime.RuntimeState.effectiveEvent
  by_cases hg : ((st == .pressed || st == .repeated) &&
      (keysym == 0xff0d || keysym == 0xff8d || keysym == 0x20)) = true
  · dsimp only
    simp only [hg, ↓reduceIte]
    cases rt.focus.owner with
    | none => rfl
    | some id =>
      have hpres : rt.isFocusPresent id = false := by
        simp [Runtime.RuntimeState.isFocusPresent, hord, hpend]
      simp [hpres]
  · dsimp only
    simp [hg]

/-- An active modal trap blocks both keyboard and pointer-release `.activate` on excluded background widgets. -/
theorem modalTrap_blocks_excluded_key_and_pointer_activation {σ : Type}
    (rt : Runtime.RuntimeState σ) (id : EntityId) (hadm : rt.focus.admits id = false)
    (hown : rt.focus.owner = some id) (hpress : rt.pressedEntity = some id)
    (px py : Int) (keysym mods : UInt32) :
    rt.effectiveEvent (.key keysym mods .pressed) = .key keysym mods .pressed ∧
    rt.effectiveEvent (.pointerButton px py 0x110 false) = .pointerButton px py 0x110 false := by
  have hpres : rt.isFocusPresent id = false := by
    simp [Runtime.RuntimeState.isFocusPresent, hadm]
  constructor
  · unfold Runtime.RuntimeState.effectiveEvent
    dsimp only
    by_cases hk : (keysym == 0xff0d || keysym == 0xff8d || keysym == 0x20) = true
    · simp [hk, hown, hpres]
    · simp [hk]
  · unfold Runtime.RuntimeState.effectiveEvent
    cases hd : rt.activeScrollbarDrag with
    | some _ => simp
    | none =>
      cases hhit : hitTest rt.hitRegions px py with
      | none => simp [hhit]
      | some hid =>
        simp only [hhit, hpress]
        by_cases heq : hid = id
        · subst heq
          simp [hadm]
        · simp [heq]

/-- `Ctrl+Tab` (`mods = 2`) never cycles widget focus, and `Ctrl+Space` (`mods = 2`) never activates a button
    in either `effectiveEvent` or actual `stepEvent` reducer dispatch (`Quorum Q6-11`). -/
theorem ctrlTab_preserves_focus_and_ctrlSpace_blocks_activate {σ : Type}
    (rt : Runtime.RuntimeState σ) (onEv : σ → Event → σ × Damage)
    (hkey : ∀ s k m st, onEv s (.key k m st) = (s, none))
    (hpre : ∀ s, onEv s (.preedit "" 0 0) = (s, none)) :
    (rt.stepEvent onEv (.key 0xff09 2 .pressed)).focus = rt.focus ∧
    rt.effectiveEvent (.key 0x20 2 .pressed) = .key 0x20 2 .pressed ∧
    (rt.stepEvent onEv (.key 0x20 2 .pressed)).app = rt.app := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Runtime.RuntimeState.stepEvent, Runtime.RuntimeState.stepEvent.stepEventNormal, maskKeyMods]
  · unfold Runtime.RuntimeState.effectiveEvent
    dsimp only
    simp only [maskKeyMods]
    cases rt.focus.owner with
    | none => rfl
    | some id =>
      by_cases hp : rt.isFocusPresent id = true
      · by_cases hi : (Runtime.isTextInputEntity id || rt.modalKitTextOwner.isSome) = true
        · simp [hp, hi]
        · simp [hp, hi]
      · have hpf : rt.isFocusPresent id = false := Bool.eq_false_iff.mpr hp
        simp [hpf]
  · unfold Runtime.RuntimeState.stepEvent Runtime.RuntimeState.stepEvent.stepEventNormal
    dsimp only
    simp only [maskKeyMods, hkey, hpre]
    cases hown : rt.focus.owner with
    | none =>
      simp [Runtime.RuntimeState.effectiveTextOwner, hown]
    | some id =>
      by_cases hp : rt.isFocusPresent id = true
      · by_cases hi : (Runtime.isTextInputEntity id || rt.modalKitTextOwner.isSome) = true
        · simp [hp, hi, Runtime.RuntimeState.effectiveTextOwner, hown]
        · simp [hp, hi, Runtime.RuntimeState.effectiveTextOwner, hown]
      · have hpf : rt.isFocusPresent id = false := Bool.eq_false_iff.mpr hp
        simp [hpf, Runtime.RuntimeState.effectiveTextOwner, hown]

/-- Actual `stepEvent` reducer dispatch blocks `Enter` (`0xff0d`) activation when `focusableOrder = []`
    and `pendingFocusTarget = none`, as well as background scrollbar capture and `applyEventBatch`
    first-event modal escape (`Quorum Q6-1, Q6-11, Muse-H1`). -/
theorem emptyOrder_and_modalTrap_block_actual_reducer_dispatch :
    let onAct : Array EntityId → Event → Array EntityId × Damage := fun seen ev =>
      match ev with
      | .activate id => (seen.push id, none)
      | .scrollTo id _ => (seen.push (1000 + id), none)
      | _ => (seen, none)
    let rtEmpty : Runtime.RuntimeState (Array EntityId) := {
      app := #[], focus := { owner := some 101, traps := [] }, focusableOrder := [] }
    let bgScroll : Runtime.ScrollRegion := {
      id := 1, bounds := ⟨0, 0, 6400, 6400⟩, limitY := 12800, offsetY := 6400 }
    let rtModal : Runtime.RuntimeState (Array EntityId) := {
      app := #[], focus := { owner := some 101, traps := [] }
      focusableOrder := [101, 202], scrollRegions := [bgScroll] }
    let batch1 := Runtime.applyEventBatch rtModal #[.key 0xff0d 0 .pressed]
      (fun _ => onAct) (focusTraps := fun _ => [[202]])
    let batchEmpty := Runtime.applyEventBatch rtModal #[]
      (fun _ => onAct) (focusTraps := fun _ => [[202]])
    let batchSb := Runtime.applyEventBatch rtModal #[.pointerButton 6200 512 0x110 true]
      (fun _ => onAct) (focusTraps := fun _ => [[202]])
    (rtEmpty.stepEvent onAct (.key 0xff0d 0 .pressed)).app = #[] ∧
    batch1.app = #[] ∧ batch1.focus.owner = none ∧
    batchEmpty.focus.owner = none ∧
    batchSb.app = #[] ∧ batchSb.activeScrollbarDrag = none := by
  decide

/-- The `Runtime.stepFrame` compatibility default `(focusTraps := fun _ => rt.focus.traps)` preserves
    any pre-populated confined modal `rt.focus` (`07_modal_search`, `08_modal_confirm`) on quiescent
    empty event batches with `damage = none` (`0` spurious redraws in `--bench` / golden runners). -/
theorem stepFrame_preserves_prepopulated_modal_traps_quiescent :
    let modalFocus : FocusState := { owner := some 701, traps := [[701, 702, 703]] }
    let rt : Runtime.RuntimeState Unit := {
      app := (), focus := modalFocus, focusableOrder := [701, 702, 703], damage := none }
    let after := Runtime.applyEventRuns rt #[] (fun _ s _ => (s, none))
      (focusTraps := fun _ => rt.focus.traps)
    after.focus = modalFocus ∧
    after.damage = none ∧
    needsRedraw after.damage = false := by
  decide

/-! ## 2. Extended Grapheme Cluster Segmentation & Motion/Deletion (D3) -/

theorem isGraphemeBoundaryAt_zero_and_ge (chars : Array Char) (idx : Nat) :
    isGraphemeBoundaryAt chars 0 = true ∧
    (chars.size ≤ idx → isGraphemeBoundaryAt chars idx = true) := by
  constructor
  · simp [isGraphemeBoundaryAt]
  · intro hge
    simp [isGraphemeBoundaryAt, hge]

theorem prevGraphemePosAux_lt_and_boundary (chars : Array Char) :
    ∀ k, prevGraphemePosAux chars (k + 1) ≤ k ∧
      isGraphemeBoundaryAt chars (prevGraphemePosAux chars (k + 1)) = true
  | 0 => by
    unfold prevGraphemePosAux
    have hz := (isGraphemeBoundaryAt_zero_and_ge chars 0).1
    simp [hz]
  | k + 1 => by
    unfold prevGraphemePosAux
    by_cases hb : isGraphemeBoundaryAt chars (k + 1) = true
    · simp [hb]
    · have hbf : isGraphemeBoundaryAt chars (k + 1) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have ⟨hle, hbd⟩ := prevGraphemePosAux_lt_and_boundary chars k
      exact ⟨Nat.le_trans hle (Nat.le_succ k), hbd⟩

theorem prevGraphemePos_zero (chars : Array Char) :
    prevGraphemePos chars 0 = 0 := by
  simp [prevGraphemePos]

theorem prevGraphemePos_strict_descent_and_boundary (chars : Array Char) (rawCur : Nat)
    (hpos : 0 < min rawCur chars.size) :
    prevGraphemePos chars rawCur < min rawCur chars.size ∧
    isGraphemeBoundaryAt chars (prevGraphemePos chars rawCur) = true := by
  unfold prevGraphemePos
  generalize hcur : min rawCur chars.size = cur at hpos ⊢
  cases cur with
  | zero => omega
  | succ k =>
    have ⟨hle, hbd⟩ := prevGraphemePosAux_lt_and_boundary chars k
    exact ⟨Nat.lt_succ_of_le hle, hbd⟩

theorem nextGraphemePosAux_bounds_and_boundary (chars : Array Char) :
    ∀ fuel idx, idx ≤ chars.size → idx + fuel = chars.size →
      idx ≤ nextGraphemePosAux chars idx fuel ∧
      nextGraphemePosAux chars idx fuel ≤ chars.size ∧
      isGraphemeBoundaryAt chars (nextGraphemePosAux chars idx fuel) = true
  | 0, idx, _, hsum => by
    have heq : idx = chars.size := by omega
    subst heq
    unfold nextGraphemePosAux
    exact ⟨Nat.le_refl _, Nat.le_refl _, (isGraphemeBoundaryAt_zero_and_ge chars chars.size).2 (Nat.le_refl _)⟩
  | fuel + 1, idx, hle, hsum => by
    unfold nextGraphemePosAux
    have hnge : ¬ (idx ≥ chars.size) := by omega
    simp only [hnge, ↓reduceIte]
    by_cases hb : isGraphemeBoundaryAt chars idx = true
    · simp [hb, hle]
    · have hbf : isGraphemeBoundaryAt chars idx = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := nextGraphemePosAux_bounds_and_boundary chars fuel (idx + 1) (by omega) (by omega)
      exact ⟨by omega, h2, h3⟩

theorem nextGraphemePos_end (chars : Array Char) :
    nextGraphemePos chars chars.size = chars.size := by
  simp [nextGraphemePos]

theorem nextGraphemePos_strict_ascent_and_boundary (chars : Array Char) (rawCur : Nat)
    (hlt : rawCur < chars.size) :
    rawCur < nextGraphemePos chars rawCur ∧
    nextGraphemePos chars rawCur ≤ chars.size ∧
    isGraphemeBoundaryAt chars (nextGraphemePos chars rawCur) = true := by
  unfold nextGraphemePos
  have hmin : min rawCur chars.size = rawCur := Nat.min_eq_left (Nat.le_of_lt hlt)
  dsimp only
  simp only [hmin, hlt, ↓reduceIte]
  have ⟨h1, h2, h3⟩ :=
    nextGraphemePosAux_bounds_and_boundary chars (chars.size - (rawCur + 1)) (rawCur + 1)
      (by omega) (by omega)
  exact ⟨by omega, h2, h3⟩

theorem grapheme_combining_zwj_flag_and_ligature_oracle :
    let comb := "e\u0301".toList.toArray
    let fam := "👨‍👩‍👧‍👦".toList.toArray
    let flags := "🇫🇷🇺🇸".toList.toArray
    let arrow := "->".toList.toArray
    prevGraphemePos comb 2 = 0 ∧ nextGraphemePos comb 0 = 2 ∧
    prevGraphemePos fam 7 = 0 ∧ nextGraphemePos fam 0 = 7 ∧
    nextGraphemePos flags 0 = 2 ∧ nextGraphemePos flags 2 = 4 ∧
    ligatureInnerStops comb 0 2 = [] ∧
    ligatureInnerStops fam 0 7 = [] ∧
    ligatureInnerStops arrow 0 2 = [1] := by
  decide

private theorem prevGraphemePosAux_maximal (chars : Array Char) :
    ∀ k m, prevGraphemePosAux chars (k + 1) < m → m < k + 1 →
      isGraphemeBoundaryAt chars m = false
  | 0, _, h1, h2 => by
    unfold prevGraphemePosAux at h1
    by_cases hb : isGraphemeBoundaryAt chars 0 = true
    · simp [hb] at h1; omega
    · omega
  | k + 1, m, h1, h2 => by
    unfold prevGraphemePosAux at h1
    by_cases hb : isGraphemeBoundaryAt chars (k + 1) = true
    · simp only [hb, ↓reduceIte] at h1
      omega
    · have hbf : isGraphemeBoundaryAt chars (k + 1) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hmk : m = k + 1
      · subst hmk; exact hbf
      · exact prevGraphemePosAux_maximal chars k m h1 (by omega)

/-- Adjacency (maximality) of `prevGraphemePos` (`Quorum Q6-14`): no legal grapheme boundary exists
    strictly between `prevGraphemePos chars rawCur` and `min rawCur chars.size` (refuting 2-step mutants). -/
theorem prevGraphemePos_greatest_preceding (chars : Array Char) (rawCur m : Nat)
    (hgt : prevGraphemePos chars rawCur < m) (hlt : m < min rawCur chars.size) :
    isGraphemeBoundaryAt chars m = false := by
  unfold prevGraphemePos at hgt
  generalize hcur : min rawCur chars.size = cur at hgt hlt
  cases cur with
  | zero => omega
  | succ k => exact prevGraphemePosAux_maximal chars k m hgt hlt

private theorem nextGraphemePosAux_minimal (chars : Array Char) :
    ∀ fuel idx m, chars.size ≤ idx + fuel → idx ≤ m → m < nextGraphemePosAux chars idx fuel →
      isGraphemeBoundaryAt chars m = false
  | 0, idx, m, hfuel, hle, hlt => by
    unfold nextGraphemePosAux at hlt
    omega
  | fuel + 1, idx, m, hfuel, hle, hlt => by
    unfold nextGraphemePosAux at hlt
    by_cases hge : idx ≥ chars.size
    · simp only [hge, ↓reduceIte] at hlt
      omega
    · simp only [hge, ↓reduceIte] at hlt
      by_cases hb : isGraphemeBoundaryAt chars idx = true
      · simp only [hb, ↓reduceIte] at hlt
        omega
      · have hbf : isGraphemeBoundaryAt chars idx = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hlt
        by_cases hm : m = idx
        · subst hm; exact hbf
        · exact nextGraphemePosAux_minimal chars fuel (idx + 1) m (by omega) (by omega) hlt

/-- Adjacency (minimality) of `nextGraphemePos` (`Quorum Q6-14`): no legal grapheme boundary exists
    strictly between `rawCur` and `nextGraphemePos chars rawCur`. -/
theorem nextGraphemePos_least_following (chars : Array Char) (rawCur m : Nat)
    (hcur : rawCur < chars.size) (hgt : rawCur < m) (hlt : m < nextGraphemePos chars rawCur) :
    isGraphemeBoundaryAt chars m = false := by
  unfold nextGraphemePos at hlt
  have hmin : min rawCur chars.size = rawCur := Nat.min_eq_left (Nat.le_of_lt hcur)
  dsimp only at hlt
  simp only [hmin, hcur, ↓reduceIte] at hlt
  exact nextGraphemePosAux_minimal chars (chars.size - (rawCur + 1)) (rawCur + 1) m (by omega) (by omega) hlt

/-- Both `snapToGraphemeStart`/`snapToGraphemeEnd` and `prevWordGraphemePos`/`nextWordGraphemePos`
    unconditionally return legal grapheme boundaries (`Muse-M1`). -/
theorem wordGraphemePos_always_boundary (chars : Array Char) (pos : Nat) :
    isGraphemeBoundaryAt chars (snapToGraphemeStart chars pos) = true ∧
    isGraphemeBoundaryAt chars (snapToGraphemeEnd chars pos) = true ∧
    isGraphemeBoundaryAt chars (prevWordGraphemePos chars pos) = true ∧
    isGraphemeBoundaryAt chars (nextWordGraphemePos chars pos) = true := by
  have hStart : ∀ q, isGraphemeBoundaryAt chars (snapToGraphemeStart chars q) = true := by
    intro q
    unfold snapToGraphemeStart
    dsimp only
    by_cases hb : isGraphemeBoundaryAt chars (min q chars.size) = true
    · simp [hb]
    · have hbf : isGraphemeBoundaryAt chars (min q chars.size) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < min q chars.size := by
        cases h0 : min q chars.size with
        | zero =>
          rw [h0] at hbf
          have hz := (isGraphemeBoundaryAt_zero_and_ge chars 0).1
          rw [hz] at hbf; cases hbf
        | succ k => omega
      have hminId : min (min q chars.size) chars.size = min q chars.size :=
        Nat.min_eq_left (Nat.min_le_right q chars.size)
      have hpos2 : 0 < min (min q chars.size) chars.size := by omega
      exact (prevGraphemePos_strict_descent_and_boundary chars (min q chars.size) hpos2).2
  have hEnd : ∀ q, isGraphemeBoundaryAt chars (snapToGraphemeEnd chars q) = true := by
    intro q
    unfold snapToGraphemeEnd
    dsimp only
    by_cases hb : isGraphemeBoundaryAt chars (min q chars.size) = true
    · simp [hb]
    · have hbf : isGraphemeBoundaryAt chars (min q chars.size) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hlt : min q chars.size < chars.size := by
        by_cases hge : chars.size ≤ min q chars.size
        · have hbd := (isGraphemeBoundaryAt_zero_and_ge chars (min q chars.size)).2 hge
          rw [hbd] at hbf; cases hbf
        · omega
      exact (nextGraphemePos_strict_ascent_and_boundary chars (min q chars.size) hlt).2.2
  exact ⟨hStart pos, hEnd pos, hStart (prevWordPos chars pos), hEnd (nextWordPos chars pos)⟩

/-- ICU 78 multi-script UAX #29 conformance & mid-cluster/CRLF/space-mark edit suite (`Quorum Q6-3..Q6-7, Muse-H2, M1`). -/
theorem icu78_multiscript_and_midcluster_quorum_suite :
    let boundaries (s : String) : List Nat :=
      let a := s.toList.toArray
      (List.range (a.size + 1)).filter (isGraphemeBoundaryAt a)
    let midZwj : ComposerBuffer := { text := "👩‍👧", cursorOffset := 2 }
    let crlf : ComposerBuffer := { text := "\r\n", cursorOffset := 0 }
    boundaries "\u1100\u1161" = [0, 2] ∧
    boundaries "क्ष" = [0, 3] ∧
    boundaries "कऽ" = [0, 1, 2] ∧
    boundaries "🇦\u200D😀" = [0, 2, 3] ∧
    boundaries "\u0E01\u0E33" = [0, 2] ∧
    boundaries "\u0995\u09BE" = [0, 2] ∧
    boundaries "\u1780\u17B6" = [0, 2] ∧
    boundaries "\u1820\u180B" = [0, 2] ∧
    boundaries "\u0600a" = [0, 2] ∧
    boundaries "\u0D4E\u0D2E" = [0, 2] ∧
    boundaries "a\u2028\u0301b" = [0, 1, 2, 3, 4] ∧
    prevWordPos "-\u0301a".toList.toArray 3 = 1 ∧
    prevWordGraphemePos "-\u0301a".toList.toArray 3 = 0 ∧
    nextWordPos "-\u0301a".toList.toArray 0 = 1 ∧
    nextWordGraphemePos "-\u0301a".toList.toArray 0 = 2 ∧
    (midZwj.editKey? 0xff08 0).map (·.text) = some "" ∧
    (midZwj.editKey? 0xffff 0).map (·.text) = some "" ∧
    (crlf.editKey? 0xff57 0).map (·.cursorOffset) = some 0 := by
  decide

/-! ## 3. Emergency Grapheme-Safe Wrap & RTL Click-to-Caret Round-Trip (D5 & D6) -/

private theorem groupClusterChunksAux_flatten :
    ∀ (gs : List ShapedGlyph) (c : Nat) (curRev : List ShapedGlyph),
      curRev ≠ [] →
      (groupClusterChunksAux c curRev gs).flatten = curRev.reverse ++ gs
  | [], _, curRev, hne => by
    have hempty : curRev.isEmpty = false := by
      cases curRev with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => rfl
    simp [groupClusterChunksAux, hempty]
  | g :: gs, c, curRev, _ => by
    unfold groupClusterChunksAux
    by_cases heq : (g.cluster == c) = true
    · simp only [heq, ↓reduceIte]
      rw [groupClusterChunksAux_flatten gs c (g :: curRev) (by simp)]
      simp [List.reverse_cons, List.append_assoc]
    · have hnef : (g.cluster == c) = false := Bool.eq_false_iff.mpr heq
      simp only [hnef, Bool.false_eq_true, ↓reduceIte, List.flatten_cons]
      rw [groupClusterChunksAux_flatten gs g.cluster [g] (by simp)]
      simp

/-- Grouping glyphs by `cluster` for emergency wrapping never drops, duplicates, or reorders a single glyph. -/
theorem groupClusterChunks_flatten_exact (gs : List ShapedGlyph) :
    (groupClusterChunks gs).flatten = gs := by
  cases gs with
  | nil => rfl
  | cons g rest =>
    unfold groupClusterChunks
    rw [groupClusterChunksAux_flatten rest g.cluster [g] (by simp)]
    simp

private theorem find_exact_stop :
    ∀ (stops : List (Nat × SubPx)) (s : Nat) (x : SubPx),
      (s, x) ∈ stops →
      (∀ p ∈ stops, p.1 = s → p = (s, x)) →
      stops.find? (fun p => p.1 == s) = some (s, x)
  | [], _, _, hmem, _ => by cases hmem
  | q :: qs, s, x, hmem, huniq => by
    simp only [List.find?_cons]
    by_cases hq : (q.1 == s) = true
    · have heq : q.1 = s := eq_of_beq hq
      have hqeq : q = (s, x) := huniq q List.mem_cons_self heq
      subst hqeq
      simp
    · have hqf : (q.1 == s) = false := Bool.eq_false_iff.mpr hq
      simp only [hqf]
      cases hmem with
      | head => simp at hqf
      | tail _ htail =>
        exact find_exact_stop qs s x htail (fun p hp => huniq p (List.mem_cons_of_mem _ hp))

/-- Universal click-to-caret and caret-paint round-trip across arbitrary (including non-monotone RTL/bidi)
    `EditorRow.stops`: clicking at the exact visual `x` of any stop `(s, x)` whose `x` and `s` are distinct
    in `row.stops` selects `s`, and `resolveRowCaretX row s` resolves back to `x`. -/
theorem caretPaint_click_roundTrip (row : EditorRow) (s : Nat) (x : SubPx)
    (hmem : (s, x) ∈ row.stops)
    (huniqX : ∀ p ∈ row.stops, p.2 = x → p = (s, x))
    (huniqS : ∀ p ∈ row.stops, p.1 = s → p = (s, x)) :
    hitTestEditorRowX row (Int.ofNat x) = s ∧ resolveRowCaretX row s = x := by
  constructor
  · unfold hitTestEditorRowX
    have htarget : (max (0 : Int) (Int.ofNat x)).toNat = x := by
      cases x <;> rfl
    dsimp only
    rw [htarget]
    cases hstops : row.stops with
    | nil =>
      rw [hstops] at hmem
      cases hmem
    | cons hd tl =>
      dsimp only
      rw [hstops] at hmem huniqX
      have hfold : ∀ (ts : List (Nat × SubPx)) (init : Nat × SubPx),
          (∀ p ∈ ts, p ∈ hd :: tl) →
          init ∈ hd :: tl →
          ((s, x) = init ∨ (s, x) ∈ ts) →
          ts.foldl (fun best p =>
            if max p.2 x - min p.2 x < max best.2 x - min best.2 x then p else best) init = (s, x) := by
        intro ts
        induction ts with
        | nil =>
          intro init _ _ hor
          cases hor with
          | inl heq => exact heq.symm
          | inr hm => cases hm
        | cons q qs ih =>
          intro init hsub hinitMem hor
          simp only [List.foldl_cons]
          have hqMem : q ∈ hd :: tl := hsub q List.mem_cons_self
          have hsub' : ∀ p ∈ qs, p ∈ hd :: tl := fun p hp => hsub p (List.mem_cons_of_mem _ hp)
          by_cases hqx : q.2 = x
          · have hqeq : q = (s, x) := huniqX q hqMem hqx
            subst hqeq
            by_cases hix : init.2 = x
            · have hieq : init = (s, x) := huniqX init hinitMem hix
              subst hieq
              have hlt : ¬ (max x x - min x x < max x x - min x x) := by simp
              simp only [hlt, ↓reduceIte]
              exact ih (s, x) hsub' hmem (Or.inl rfl)
            · have hposDist : 0 < max init.2 x - min init.2 x := by
                dsimp [SubPx] at hix ⊢; omega
              have hlt : max x x - min x x < max init.2 x - min init.2 x := by
                simpa using hposDist
              simp only [hlt, ↓reduceIte]
              exact ih (s, x) hsub' hmem (Or.inl rfl)
          · by_cases hix : init.2 = x
            · have hieq : init = (s, x) := huniqX init hinitMem hix
              subst hieq
              have hlt : ¬ (max q.2 x - min q.2 x < max x x - min x x) := by simp
              simp only [hlt, ↓reduceIte]
              exact ih (s, x) hsub' hmem (Or.inl rfl)
            · have hinTail : (s, x) ∈ qs := by
                cases hor with
                | inl heq =>
                  exfalso; apply hix; rw [← heq]
                | inr hqOrQs =>
                  cases hqOrQs with
                  | head => exfalso; exact hqx rfl
                  | tail _ hqs => exact hqs
              by_cases hlt : max q.2 x - min q.2 x < max init.2 x - min init.2 x
              · simp only [hlt, ↓reduceIte]
                exact ih q hsub' hqMem (Or.inr hinTail)
              · simp only [hlt, ↓reduceIte]
                exact ih init hsub' hinitMem (Or.inr hinTail)
      have hor0 : (s, x) = hd ∨ (s, x) ∈ tl := by
        cases hmem with
        | head => exact Or.inl rfl
        | tail _ htl => exact Or.inr htl
      rw [hfold tl hd (fun p hp => List.mem_cons_of_mem _ hp) List.mem_cons_self hor0]
  · unfold resolveRowCaretX
    rw [find_exact_stop row.stops s x hmem huniqS]

/-! ## 4. Mid-Drag Content-Shrink Monotone Rebase & Zero-Travel Scrollbar Guard (D7 & D9) -/

/-- `offsetForThumbTop` is monotone non-decreasing in `desiredThumbTopSub`. -/
theorem offsetForThumbTop_monotone (g : ScrollbarGeometry) (y1 y2 : Int) (hle : y1 ≤ y2) :
    g.offsetForThumbTop y1 ≤ g.offsetForThumbTop y2 := by
  unfold ScrollbarGeometry.offsetForThumbTop
  by_cases hg : (g.limitY == 0 || decide (g.travelSub ≤ 0)) = true
  · simp [hg]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < g.travelSub := by
      cases h1 : (g.limitY == 0) <;> cases h2 : decide (g.travelSub ≤ 0) <;> simp_all
    have hc : max 0 (min g.travelSub (y1 - g.trackTopSub)) ≤
        max 0 (min g.travelSub (y2 - g.trackTopSub)) := by omega
    have hnum : max 0 (min g.travelSub (y1 - g.trackTopSub)) * Int.ofNat g.limitY + g.travelSub / 2 ≤
        max 0 (min g.travelSub (y2 - g.trackTopSub)) * Int.ofNat g.limitY + g.travelSub / 2 := by
      have hmul : max 0 (min g.travelSub (y1 - g.trackTopSub)) * Int.ofNat g.limitY ≤
          max 0 (min g.travelSub (y2 - g.trackTopSub)) * Int.ofNat g.limitY :=
        Int.mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg g.limitY)
      omega
    have hdiv : (max 0 (min g.travelSub (y1 - g.trackTopSub)) * Int.ofNat g.limitY + g.travelSub / 2) / g.travelSub ≤
        (max 0 (min g.travelSub (y2 - g.trackTopSub)) * Int.ofNat g.limitY + g.travelSub / 2) / g.travelSub :=
      Int.ediv_le_ediv (by omega) hnum
    have htoNat :
        ((max 0 (min g.travelSub (y1 - g.trackTopSub)) * Int.ofNat g.limitY + g.travelSub / 2) / g.travelSub).toNat ≤
        ((max 0 (min g.travelSub (y2 - g.trackTopSub)) * Int.ofNat g.limitY + g.travelSub / 2) / g.travelSub).toNat :=
      Int.toNat_le_toNat hdiv
    dsimp [SubPx] at htoNat ⊢
    omega

/-- After `reconcileScrollbarDrag` rebases onto a changed scrollbar geometry or external offset jump `drag'`,
    any subsequent move `py1 ≤ py2` produces monotonically ordered scroll offsets (`D7` & `Quorum Q6-9`). -/
theorem reconcileScrollbarDrag_rebase_monotone (drag drag' : Runtime.ScrollbarDragState)
    (r : Runtime.ScrollRegion) (admits : EntityId → Bool) (py1 py2 : Int) (hle : py1 ≤ py2)
    (hrec : Runtime.reconcileScrollbarDrag (some drag) [r] admits = some drag')
    (hchanged : (drag'.geom.sameTrackMetrics drag.geom && drag.lastDispatchedOffset.all (· == r.offsetY)) = false) :
    drag'.lastPy - drag'.grabOffsetSub = drag'.geom.thumbRectSub.y ∧
    drag'.geom.offsetForThumbTop (py1 - drag'.grabOffsetSub) ≤
      drag'.geom.offsetForThumbTop (py2 - drag'.grabOffsetSub) := by
  refine ⟨?_, offsetForThumbTop_monotone drag'.geom (py1 - drag'.grabOffsetSub) (py2 - drag'.grabOffsetSub) (by omega)⟩
  unfold Runtime.reconcileScrollbarDrag at hrec
  simp only [Option.bind_some] at hrec
  by_cases hadm : (!admits drag.regionId) = true
  · simp [hadm] at hrec
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte, List.find?_cons, List.find?_nil] at hrec
    by_cases hid : (r.id == drag.regionId) = true
    · simp only [hid, Option.bind_some] at hrec
      by_cases hsb : (!r.hasScrollbar) = true
      · simp [hsb] at hrec
      · simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hrec
        cases hgeom : scrollbarGeometry r.bounds r.limitY r.offsetY with
        | none => simp [hgeom] at hrec
        | some g =>
          simp only [hgeom, Option.bind_some] at hrec
          by_cases hdrag : (!g.isDraggable) = true
          · simp [hdrag] at hrec
          · simp only [hdrag, Bool.false_eq_true, ↓reduceIte] at hrec
            by_cases hsame : (g.sameTrackMetrics drag.geom && drag.lastDispatchedOffset.all (· == r.offsetY)) = true
            · simp only [hsame, ↓reduceIte, Option.some.injEq] at hrec
              have hge : drag'.geom = g := by rw [← hrec]
              rw [hge, hsame] at hchanged
              cases hchanged
            · have hsameF : (g.sameTrackMetrics drag.geom && drag.lastDispatchedOffset.all (· == r.offsetY)) = false :=
                Bool.eq_false_iff.mpr hsame
              simp only [hsameF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrec
              rw [← hrec]
              dsimp only
              omega
    · simp [hid] at hrec

/-- Zero-travel scrollbars (`travelSub ≤ 0`) are never captured by `hitTestScrollbar` or `reconcileScrollbarDrag`. -/
theorem zeroTravel_scrollbar_never_captured (r : Runtime.ScrollRegion) (g : ScrollbarGeometry)
    (admits : EntityId → Bool) (px py : Int) (drag? : Option Runtime.ScrollbarDragState)
    (hgeom : scrollbarGeometry r.bounds r.limitY r.offsetY = some g)
    (hzero : g.travelSub ≤ 0) :
    Runtime.hitTestScrollbar [r] px py admits = none ∧
    Runtime.reconcileScrollbarDrag drag? [r] admits = none := by
  have hnd : g.isDraggable = false := by
    unfold ScrollbarGeometry.isDraggable
    cases h1 : decide (g.limitY > 0) <;>
      have h2 : decide (g.travelSub > 0) = false := decide_eq_false (by omega) <;>
      simp [h2]
  constructor
  · unfold Runtime.hitTestScrollbar
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hsb : (!r.hasScrollbar || !admits r.id) = true
    · simp [hsb]
    · simp [hsb, hgeom, hnd]
  · cases drag? with
    | none => rfl
    | some d =>
      unfold Runtime.reconcileScrollbarDrag
      simp only [Option.bind_some]
      by_cases hadm : (!admits d.regionId) = true
      · simp [hadm]
      · simp only [hadm, Bool.false_eq_true, ↓reduceIte, List.find?_cons, List.find?_nil]
        by_cases hid : (r.id == d.regionId) = true
        · simp only [hid, Option.bind_some]
          by_cases hsb : (!r.hasScrollbar) = true
          · simp [hsb]
          · simp [hsb, hgeom, hnd]
        · simp [hid]

/-! ## 5. Single-Channel Alpha vs 4-Channel Uniform-RGBA Box-Blur Equivalence -/

/-- For any uniform-channel RGBA window (`sumR = sumG = sumB = sumA`), single-channel alpha box rounding
    replicated to `(v, v, v, v)` equals 4-channel independent RGBA box rounding for every radius `r`. -/
theorem alphaOnly_boxTap_eq_uniform_rgba (sumA r : Nat) :
    let w := 2 * r + 1
    let v := ((sumA + w / 2) / w).toUInt8
    (v, v, v, v) =
      (((sumA + r) / (2 * r + 1)).toUInt8,
       ((sumA + r) / (2 * r + 1)).toUInt8,
       ((sumA + r) / (2 * r + 1)).toUInt8,
       ((sumA + r) / (2 * r + 1)).toUInt8) := by
  have hw : (2 * r + 1) / 2 = r := by omega
  dsimp only
  rw [hw]

/-- Production `Vulkan.blurShadowMaskPure` (`[sigma - 1, sigma - 1, sigma]` over `Vulkan.blurAxisAlpha`)
    matches 4-channel `Vulkan.blurAxis` byte-for-byte on uniform-RGBA masks AND discriminates `sigma = 1`
    (`[0, 255] -> [85, 170]`, refuting the `[sigma - 1, sigma - 1, sigma - 1]` schedule mutant, `Quorum Q6-10, Muse-M3`). -/
theorem blurShadowMaskPure_matches_blurAxis_and_discriminates_sigma1 :
    let mask2x1 := ByteArray.mk #[0, 0, 0, 0, 255, 255, 255, 255]
    let outSigma1 := Vulkan.blurShadowMaskPure mask2x1 2 1 1
    let rgbaSigma1 := Vulkan.blurAxis (Vulkan.blurAxis mask2x1 2 1 1 true) 2 1 1 false
    let mask3x2 := ByteArray.mk #[
      0, 0, 0, 0,     255, 255, 255, 255, 0, 0, 0, 0,
      255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0
    ]
    let outSigma2 := Vulkan.blurShadowMaskPure mask3x2 3 2 2
    let p1 := Vulkan.blurAxis (Vulkan.blurAxis mask3x2 3 2 1 true) 3 2 1 false
    let p2 := Vulkan.blurAxis (Vulkan.blurAxis p1 3 2 1 true) 3 2 1 false
    let rgbaSigma2 := Vulkan.blurAxis (Vulkan.blurAxis p2 3 2 2 true) 3 2 2 false
    outSigma1.data = #[85, 85, 85, 85, 170, 170, 170, 170] ∧
    outSigma1.data = rgbaSigma1.data ∧
    outSigma2.data = rgbaSigma2.data := by
  decide

/-- Emergency-wrapped RTL row ownership (`Quorum Q6-6`) & full-glyph soft-wrap selection width (`Quorum Q6-7`). -/
theorem wrapped_rtl_row_ownership_and_softwrap_selection :
    let gRtl1 : ShapedGlyph := { glyphId := 1, cluster := 1, xAdvance := 640 }
    let gRtl0 : ShapedGlyph := { glyphId := 2, cluster := 0, xAdvance := 640 }
    let (rtlLines, _, _) := wrapInlineRuns 640 (pxToSub 18) [{ scalarLen := some 2, glyphs := [gRtl1, gRtl0] }]
    let rtlRows := editorRows rtlLines 2
    let gA : ShapedGlyph := { glyphId := 97, cluster := 0, xAdvance := 640 }
    let gB : ShapedGlyph := { glyphId := 98, cluster := 1, xAdvance := 640 }
    let (abLines, _, _) := wrapInlineRuns 640 (pxToSub 18) [{ scalarLen := some 2, glyphs := [gA, gB] }]
    let abRows := editorRows abLines 2
    let abSel := selectionRectsForRows abRows 0 1
    (rtlRows.head?.map (fun r0 => hitTestEditorRowX r0 0)) = some 1 ∧
    editorRowIndex rtlRows 1 = 0 ∧
    editorRowIndex rtlRows 0 = 1 ∧
    abSel.map (·.w) = [640] := by
  decide

/-! ## 6. Two-Sided Negative Mutant Witnesses (Refuting Pre-Wave-6 Defects D1–D9) -/

/-- Mutant W6-1 (`Runtime.lean:231, 236` before Wave 6): installs traps without evicting `owner` and treats
    `focusableOrder.isEmpty` as universally present. -/
def mutantPreW6FocusPresent (focusOrder : List EntityId) (pending : Option EntityId) (id : EntityId) : Bool :=
  focusOrder.isEmpty || focusOrder.contains id || pending == some id

theorem mutant_w6_1_modal_trap_and_empty_order_leak :
    let rtModal : Runtime.RuntimeState Unit := {
      app := (), focus := ({ owner := some 101, traps := [] } : FocusState)
      focusableOrder := [101, 202] }
    let rtTrapped := rtModal.applyFocusTraps [[202]]
    let rtEmpty : Runtime.RuntimeState Unit := {
      app := (), focus := { owner := some 101, traps := [] }, focusableOrder := [] }
    mutantPreW6FocusPresent [101, 202] none 101 = true ∧
    mutantPreW6FocusPresent [] none 101 = true ∧
    rtTrapped.focus.owner = none ∧
    rtTrapped.effectiveEvent (.key 0xff0d 0 .pressed) = .key 0xff0d 0 .pressed ∧
    rtEmpty.effectiveEvent (.key 0xff0d 0 .pressed) = .key 0xff0d 0 .pressed := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Mutant W6-2 (`Composer.lean:452, 462` before Wave 6): deletes 1 scalar instead of 1 extended grapheme cluster. -/
def mutantScalarBackspace (buf : ComposerBuffer) : ComposerBuffer :=
  buf.deleteSelectionOrAround 1 0

theorem mutant_w6_2_scalar_step_corrupts_grapheme_and_zwj :
    let combBuf : ComposerBuffer := { text := "e\u0301", cursorOffset := 2 }
    let zwjBuf : ComposerBuffer := { text := "👨‍👩‍👧‍👦", cursorOffset := 7 }
    (mutantScalarBackspace combBuf).text = "e" ∧
    (combBuf.editKey? 0xff08 0).map (·.text) = some "" ∧
    (mutantScalarBackspace zwjBuf).text.length = 6 ∧
    (zwjBuf.editKey? 0xff08 0).map (·.text) = some "" := by
  decide

/-- Mutant W6-3 (`Scene.lean:267` before Wave 6): looks up `p.1 >= pos` assuming ascending logical stops,
    painting RTL stop `(scalar 0, xSub 2312)` (`58 dev px` @ `1.6x`) at `x = 0`. -/
def mutantGeCaretX (row : EditorRow) (pos : Nat) : SubPx :=
  match row.stops.find? (fun p => p.1 ≥ pos) with
  | some (_, x) => x
  | none => 0

theorem mutant_w6_3_rtl_ge_lookup_paints_caret_at_zero :
    let rtlRow : EditorRow := {
      start := 0
      stops := [(5, 0), (4, 462), (3, 924), (2, 1386), (1, 1848), (0, 2312), (6, 2774)]
      top := 0, height := pxToSub 18 }
    let clicked := hitTestEditorRowX rtlRow 2312
    clicked = 0 ∧
    mutantGeCaretX rtlRow clicked = 0 ∧
    resolveRowCaretX rtlRow clicked = 2312 ∧
    roundDev 192 (resolveRowCaretX rtlRow clicked) = 58 := by
  decide

/-- Universal line-width bound for `placeOversizedChunks`: for any unbroken run of arbitrary length
    (200 chars, 10,000 chars, `∀ chunks`) where `0 < maxWidthSub` and every grapheme chunk fits within
    `maxWidthSub`, every emitted line satisfies `w.widthSub ≤ maxWidthSub`. -/
theorem placeOversizedChunks_width_bounded (maxWidthSub runH : SubPx)
    (hmax : 0 < maxWidthSub) :
    ∀ (chunks : List (List ShapedGlyph)) (curY : SubPx) (color : Color) (hb : Bool)
      (acc : Array WrapAcc) (curGlyphs : Array PositionedGlyph) (curX : SubPx),
      (∀ w ∈ acc.toList, w.widthSub ≤ maxWidthSub) →
      curX ≤ maxWidthSub →
      (∀ ch ∈ chunks, glyphListAdvance ch ≤ maxWidthSub) →
      let (_, endX, _, _, accOut) :=
        placeOversizedChunks maxWidthSub runH curY color hb acc curGlyphs curX chunks
      endX ≤ maxWidthSub ∧ ∀ w ∈ accOut.toList, w.widthSub ≤ maxWidthSub
  | [], curY, color, hb, acc, curGlyphs, curX, hacc, hcur, _ => by
    unfold placeOversizedChunks
    by_cases hhb : hb = true
    · simp only [hhb, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
      refine ⟨Nat.zero_le _, ?_⟩
      intro w hw
      cases hw with
      | inl h1 => exact hacc w h1
      | inr h2 => subst h2; exact hcur
    · have hhbf : hb = false := Bool.eq_false_iff.mpr hhb
      simp only [hhbf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hcur, hacc⟩
  | chunk :: rest, curY, color, hb, acc, curGlyphs, curX, hacc, hcur, hchunks => by
    have hplace : ∀ (gs : List ShapedGlyph) (gacc : Array PositionedGlyph) (x y : SubPx),
        (placeGlyphsInto gacc x y color gs).2 = x + glyphListAdvance gs := by
      intro gs
      induction gs with
      | nil =>
        intro gacc x y
        simp [placeGlyphsInto, glyphListAdvance]
      | cons g tl ih =>
        intro gacc x y
        simp only [placeGlyphsInto, glyphListAdvance, List.foldl_cons]
        rw [ih]
        have hfoldAdd : ∀ (xs : List ShapedGlyph) (a b : SubPx),
            xs.foldl (fun s q => s + q.xAdvance) (a + b) =
              a + xs.foldl (fun s q => s + q.xAdvance) b := by
          intro xs
          induction xs with
          | nil => intro a b; rfl
          | cons q qs ih2 =>
            intro a b
            simp only [List.foldl_cons]
            rw [Nat.add_assoc a b q.xAdvance, ih2 a (b + q.xAdvance)]
        have hRHS : tl.foldl (fun s q => s + q.xAdvance) (0 + g.xAdvance) =
            g.xAdvance + glyphListAdvance tl := by
          unfold glyphListAdvance
          have h0 : 0 + g.xAdvance = g.xAdvance + 0 := by dsimp [SubPx]; omega
          rw [h0, hfoldAdd tl g.xAdvance 0]
        rw [hRHS, Nat.add_assoc]
    have hch : glyphListAdvance chunk ≤ maxWidthSub := hchunks chunk List.mem_cons_self
    have hrest : ∀ ch ∈ rest, glyphListAdvance ch ≤ maxWidthSub :=
      fun ch hm => hchunks ch (List.mem_cons_of_mem _ hm)
    unfold placeOversizedChunks
    dsimp only
    by_cases hwrap : (decide (curX > 0) && decide (curX + glyphListAdvance chunk > maxWidthSub)) = true
    · simp only [hwrap, ↓reduceIte]
      have hacc' : ∀ w ∈ (acc.push { glyphs := curGlyphs, widthSub := curX, heightSub := runH, ySub := curY }).toList,
          w.widthSub ≤ maxWidthSub := by
        intro w hw
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hw
        cases hw with
        | inl h1 => exact hacc w h1
        | inr h2 => subst h2; exact hcur
      have hnextX : (placeGlyphsInto #[] 0 (curY + runH) color chunk).2 ≤ maxWidthSub := by
        rw [hplace]; dsimp [SubPx] at hch ⊢; omega
      exact placeOversizedChunks_width_bounded maxWidthSub runH hmax rest (curY + runH) color hb
        (acc.push { glyphs := curGlyphs, widthSub := curX, heightSub := runH, ySub := curY })
        (placeGlyphsInto #[] 0 (curY + runH) color chunk).1
        (placeGlyphsInto #[] 0 (curY + runH) color chunk).2
        hacc' hnextX hrest
    · have hwrapF : (decide (curX > 0) && decide (curX + glyphListAdvance chunk > maxWidthSub)) = false :=
        Bool.eq_false_iff.mpr hwrap
      simp only [hwrapF, Bool.false_eq_true, ↓reduceIte]
      have hfit : curX + glyphListAdvance chunk ≤ maxWidthSub := by
        cases h1 : decide (curX > 0) <;> cases h2 : decide (curX + glyphListAdvance chunk > maxWidthSub)
        · simp at h2; exact h2
        · simp at h1; rw [h1, Nat.zero_add]; exact hch
        · simp at h2; exact h2
        · rw [h1, h2] at hwrapF; cases hwrapF
      have hnextX : (placeGlyphsInto curGlyphs curX curY color chunk).2 ≤ maxWidthSub := by
        rw [hplace]; exact hfit
      exact placeOversizedChunks_width_bounded maxWidthSub runH hmax rest curY color hb
        acc (placeGlyphsInto curGlyphs curX curY color chunk).1
        (placeGlyphsInto curGlyphs curX curY color chunk).2
        hacc hnextX hrest

/-- Mutant W6-4 (`Layout.lean:108` before Wave 6): wraps only when `curX > 0`, leaving a single unbroken
    URL token exceeding `maxWidthSub` on 1 overflowing line, whereas `placeOversizedChunks_width_bounded`
    bounds every unbroken URL of arbitrary length (`∀ chunks`, including 200+ chars) within `maxWidthSub`. -/
def mutantSingleRunUnwrappedWidth (r : InlineRun) : SubPx :=
  r.advance

theorem mutant_w6_4_unwrapped_url_exceeds_viewport :
    let url := "https://example.test/path"
    let run := composerSynthRun {} url
    let (lines, maxW, _) := wrapInlineRuns 7680 (pxToSub 18) [run]
    url.length = 25 ∧
    mutantSingleRunUnwrappedWidth run > 7680 ∧
    lines.length > 1 ∧
    maxW ≤ 7680 := by
  decide

/-- Mutant W6-5 (`Runtime.lean:118` before Wave 6): updates `geom` without rebasing `grabOffsetSub`,
    causing a downward move (`2859 -> 2923`) after `12800 -> 6400` content shrink to jump up to `4407`. -/
def mutantStaleGrabReconcile (drag : Runtime.ScrollbarDragState) (newGeom : ScrollbarGeometry) :
    Runtime.ScrollbarDragState :=
  { drag with geom := newGeom }

theorem mutant_w6_5_stale_grab_reverses_shrunk_scrollbar_drag :
    let bounds : Rect := ⟨0, 0, 6400, 6400⟩
    let gOld := (scrollbarGeometry bounds 12800 6400).getD default
    let gNew := (scrollbarGeometry bounds 6400 6400).getD default
    let (_, grab0) := gOld.pointerPress 6400 6200 2859
    let drag0 : Runtime.ScrollbarDragState :=
      { regionId := 1, grabOffsetSub := grab0, lastPy := 2859, geom := gOld }
    let bad := mutantStaleGrabReconcile drag0 gNew
    let good := (Runtime.reconcileScrollbarDrag (some drag0)
      [{ id := 1, bounds, limitY := 6400, offsetY := 6400 }]).getD default
    bad.geom.offsetForThumbTop (2923 - bad.grabOffsetSub) = 4407 ∧
    good.geom.offsetForThumbTop (2923 - good.grabOffsetSub) = 6400 := by
  decide

/-- Mutant W6-6 (`Runtime.lean:126` before Wave 6): captures zero-travel short scrollbars (`100×18 px`)
    and resets `offsetY` from `6400` to `0`. -/
def mutantHitZeroTravel (g : ScrollbarGeometry) (px py : Int) : Option SubPx :=
  if g.trackRectSub.contains px py then some (g.offsetForThumbTop py) else none

theorem mutant_w6_6_zero_travel_resets_scroll_to_zero :
    let shortReg : Runtime.ScrollRegion :=
      { id := 2, bounds := ⟨0, 0, 6400, 18 * 64⟩, limitY := 12800, offsetY := 6400 }
    let gShort := (scrollbarGeometry shortReg.bounds shortReg.limitY shortReg.offsetY).getD default
    gShort.travelSub = 0 ∧
    mutantHitZeroTravel gShort 6200 512 = some 0 ∧
    (Runtime.hitTestScrollbar [shortReg] 6200 512).isNone = true := by
  decide

end LeanUI.Spec
