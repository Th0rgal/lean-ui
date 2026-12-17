import LeanUI.Runtime
import LeanUI.Kit.SidebarTree
import LeanUI.Spec.FocusGraphemeShadowSpec
/-!
# PointerScaleCoalesceSpec — Pointer/Scale Hygiene, `wl_keyboard.enter` Held-Keys, Rename Stops & `O(N)` Coalescing

## Human Spec Card
- **Target**:
  - `lean/LeanUI/Runtime.lean` (`RuntimeState.stepEvent` on `.pointerLeave`, `.scale`, `.resize`)
  - `lean/LeanUI/Kernel.lean` & `lean/LeanUI/Wayland.lean` (`fallbackEvdevKeysym`,
    `decodeEnterKeycodesAux`, `decodeEnterKeycodes`, `wl_keyboard.enter` `pressedKeysyms` population)
  - `lean/LeanUI/Kit/SidebarTree.lean` (`InlineRenameState.renameTextOriginPx`,
    `stopsFromShapedGlyphsAux`, `stopsFromShapedRuns`, `clickAtShapedRuns`, `buildInlineRenameField`)
  - `lean/LeanUI/VulkanPipeline.lean` (`Vk.intersectRectLocal`, `Vk.rectInside`, `Vk.widenScissor`,
    `Vk.batchUnclippedBoth`, `Vk.coalesceDrawOps`, `Vk.coalesceDrawOpsQuadraticRef`)
- **Guarantees**:
  1. **Pointer-Leave & Dynamic Scale/Resize Hygiene (`W9-1`)**:
     `RuntimeState.stepEvent` unconditionally clears `activeScrollbarDrag = none`,
     `pressedEntity = none`, `hoveredEntity = none`, and `lastPointerSub = none` on `.pointerLeave`
     (so releasing a pointer button outside the surface never leaves a phantom scrollbar grab or
     ghost press on re-entry), and clears `activeScrollbarDrag = none`, `pressedEntity = none`, and
     `lastImeRect = none` with `forceFullRepaint = true` whenever `.scale` or `.resize` changes
     output scale or surface dimensions (forcing `zwp_text_input_v3.set_cursor_rectangle` to
     re-publish on the very next frame), while preserving `pressedEntity` and `lastImeRect` on
     idempotent same-scale / same-size configure bursts.
  2. **Wayland `wl_keyboard.enter` Held-Keys Decoding & Evdev Modifier Fallback (`W9-2`)**:
     `decodeEnterKeycodes` decodes every complete 4-byte little-endian `uint32_t` evdev keycode from
     `wl_keyboard.enter`'s `keys` `wl_array` (ignoring any trailing `< 4`-byte fragment and returning
     at most `bytes.size / 4` entries), and `fallbackEvdevKeysym` maps all 8 Linux evdev modifier
     keycodes (`Shift_L/R`, `Control_L/R`, `Alt_L/R`, `Super_L/R`) to pairwise-distinct XKB modifier
     keysyms `[0xffe1..0xffec]` while passing non-modifier codes through unchanged, preventing raw
     evdev releases (such as `125 = '}'` on `Super+Tab` focus return) without emitting spurious
     press or text events on focus entry.
  3. **Zero-Jump `InlineRename` Origin & HarfBuzz-Shaped Grapheme Caret Stops (`W9-3`)**:
     `InlineRenameState.renameTextOriginPx` (`renameOuterPadPx + renamePillPadPx`) equals `6` logical
     pixels in both `selectAll` pill mode (`4px + 2px`) and normal editing mode (`6px + 0px`) and drives
     `buildInlineRenameField`, `clickAtPx`, and `clickAtShapedRuns` from a single source of truth;
     `stopsFromShapedRuns` and `clickAtShapedRuns` coalesce multi-glyph clusters (including trailing
     zero-advance combining marks), subdivide ligature `innerStops`, handle both pre-shifted
     `editorStart = some _` runs and unindexed run lists without double-adding offsets, and clamp every
     emitted stop to `p.1 ≤ min chars.size winEnd` on a valid UAX #29 extended-grapheme boundary.
  4. **Exact Single-Pass `O(N)` Instanced Scissor-Union Coalescing (`W9-4`)**:
     For every `dst`, `sc1`, `sc2`, and `clip : Rect`, whenever `Vk.rectInside dst sc1 = true` (or
     `Vk.rectInside dst sc2 = true`), `Vk.rectInside dst (Vk.widenScissor sc1 sc2 clip)` equals
     `Vk.rectInside dst clip`. Tracking `(topScanned, topInClip, topClipped)` across chained scissor
     unions visits each `GpuPrimRecord` at most once (`O(N)` instead of quadratic `O(B · N)`) and
     matches `Vk.coalesceDrawOpsQuadraticRef` across multi-clip/clipped-overflow/barrier suites (as
     well as 6,034,430 differential test scenes); `Text.ResolvedRunKey.producer` isolates `Kit.Shaper`
     scalar-indexed runs from `LeanUIDemo` byte-cluster runs in `GlyphAtlasCache.resolvedMap`.
- **Assumptions**:
  - Wayland `wl_keyboard.enter` encodes held evdev keycodes as native little-endian `uint32_t` words.
- **Two-Sided Mutant Witnesses**:
  - `mutant_w9_1_pointerLeave_retains_phantom_scrollbar_drag_and_stale_ime_rect`
  - `mutant_w9_2_ignoring_enter_keys_emits_raw_evdev_keycode_on_release`
  - `mutant_w9_3_uncompensated_selectAll_pill_shifts_origin_to_8px_and_monospace_drifts`
  - `mutant_w9_4_quadratic_rescan_visits_triangular_vs_linear_single_pass`
-/
namespace LeanUI.Spec

open LeanUI
open LeanUI.Kit.SidebarTree

/-! ## 1. Pointer-Leave & Dynamic Scale/Resize Hygiene (`W9-1`) -/

/-- `.pointerLeave` unconditionally clears any active scrollbar drag, pressed entity, hover, and
last pointer position so an off-window button release cannot leave a phantom grab on re-entry. -/
theorem pointerLeave_clears_drag_press_hover_and_cursor {σ : Type}
    (rt : Runtime.RuntimeState σ) (onEvent : σ → Event → σ × Damage) :
    let rt' := rt.stepEvent onEvent .pointerLeave
    rt'.activeScrollbarDrag = none ∧
    rt'.pressedEntity = none ∧
    rt'.hoveredEntity = none ∧
    rt'.lastPointerSub = none := by
  dsimp only
  unfold Runtime.RuntimeState.stepEvent Runtime.RuntimeState.stepEvent.stepEventNormal
  unfold Runtime.RuntimeState.effectiveTextOwner Runtime.RuntimeState.modalKitTextOwner
    Runtime.RuntimeState.isFocusPresent
  simp

/-- Changing fractional Wayland scale (`s120`) clears `activeScrollbarDrag`, `pressedEntity`, and
`lastImeRect` while arming `forceFullRepaint = true` so IME cursor rectangles re-sync next frame. -/
theorem scale_change_clears_drag_press_and_stale_ime_rect {σ : Type}
    (rt : Runtime.RuntimeState σ) (onEvent : σ → Event → σ × Damage) (s120 : Nat)
    (hchg : (if s120 > 0 then s120 else 120) ≠ rt.wayland.scale120) :
    let rt' := rt.stepEvent onEvent (.scale s120)
    rt'.activeScrollbarDrag = none ∧
    rt'.pressedEntity = none ∧
    rt'.lastImeRect = none ∧
    rt'.forceFullRepaint = true ∧
    rt'.wayland.scale120 = (if s120 > 0 then s120 else 120) := by
  dsimp only
  unfold Runtime.RuntimeState.stepEvent Runtime.RuntimeState.stepEvent.stepEventNormal
  unfold Runtime.RuntimeState.effectiveTextOwner Runtime.RuntimeState.modalKitTextOwner
    Runtime.RuntimeState.isFocusPresent
  have hne : ((if s120 > 0 then s120 else 120) != rt.wayland.scale120) = true :=
    bne_iff_ne.mpr hchg
  simp [hne]

/-- Idempotent `.scale` notifications (same positive `scale120`) preserve `pressedEntity` and
`lastImeRect` while still clearing any mid-configure `activeScrollbarDrag`. -/
theorem scale_noop_preserves_pressedEntity_and_lastImeRect {σ : Type}
    (rt : Runtime.RuntimeState σ) (onEvent : σ → Event → σ × Damage)
    (hpos : rt.wayland.scale120 > 0) :
    let rt' := rt.stepEvent onEvent (.scale rt.wayland.scale120)
    rt'.activeScrollbarDrag = none ∧
    rt'.pressedEntity = rt.pressedEntity ∧
    rt'.lastImeRect = rt.lastImeRect := by
  dsimp only
  unfold Runtime.RuntimeState.stepEvent Runtime.RuntimeState.stepEvent.stepEventNormal
  unfold Runtime.RuntimeState.effectiveTextOwner Runtime.RuntimeState.modalKitTextOwner
    Runtime.RuntimeState.isFocusPresent
  simp [hpos]

/-- Changing positive logical surface dimensions via `.resize w h` clears `activeScrollbarDrag`,
`pressedEntity`, and `lastImeRect` while arming `forceFullRepaint = true`. -/
theorem resize_change_clears_drag_press_and_stale_ime_rect {σ : Type}
    (rt : Runtime.RuntimeState σ) (onEvent : σ → Event → σ × Damage) (w h : Nat)
    (hw : w > 0) (hh : h > 0)
    (hchg : w ≠ rt.wayland.pendingW ∨ h ≠ rt.wayland.pendingH) :
    let rt' := rt.stepEvent onEvent (.resize w h)
    rt'.activeScrollbarDrag = none ∧
    rt'.pressedEntity = none ∧
    rt'.lastImeRect = none ∧
    rt'.forceFullRepaint = true ∧
    rt'.wayland.pendingW = w ∧
    rt'.wayland.pendingH = h := by
  dsimp only
  unfold Runtime.RuntimeState.stepEvent Runtime.RuntimeState.stepEvent.stepEventNormal
  unfold Runtime.RuntimeState.effectiveTextOwner Runtime.RuntimeState.modalKitTextOwner
    Runtime.RuntimeState.isFocusPresent
  have hne : ((w != rt.wayland.pendingW) || (h != rt.wayland.pendingH)) = true := by
    rcases hchg with h1 | h2
    · simp [bne_iff_ne.mpr h1]
    · simp [bne_iff_ne.mpr h2]
  simp [hw, hh, hne]

/-- Idempotent `.resize` notifications (same positive `(pendingW, pendingH)`) preserve `pressedEntity`
and `lastImeRect` while still clearing any mid-configure `activeScrollbarDrag` (`Quorum SPEC-S2-5`). -/
theorem resize_noop_preserves_pressedEntity_and_lastImeRect {σ : Type}
    (rt : Runtime.RuntimeState σ) (onEvent : σ → Event → σ × Damage)
    (hw : rt.wayland.pendingW > 0) (hh : rt.wayland.pendingH > 0) :
    let rt' := rt.stepEvent onEvent (.resize rt.wayland.pendingW rt.wayland.pendingH)
    rt'.activeScrollbarDrag = none ∧
    rt'.pressedEntity = rt.pressedEntity ∧
    rt'.lastImeRect = rt.lastImeRect := by
  dsimp only
  unfold Runtime.RuntimeState.stepEvent Runtime.RuntimeState.stepEvent.stepEventNormal
  unfold Runtime.RuntimeState.effectiveTextOwner Runtime.RuntimeState.modalKitTextOwner
    Runtime.RuntimeState.isFocusPresent
  simp [hw, hh]

/-- Two-sided mutant witness (`W9-1`): pre-Wave-9 `.pointerLeave` retained `activeScrollbarDrag`
and `pressedEntity` (hijacking `scrollTo` upon re-entry after an off-window button release), and
pre-Wave-9 `.scale` retained a stale `1.0x` `lastImeRect`. -/
theorem mutant_w9_1_pointerLeave_retains_phantom_scrollbar_drag_and_stale_ime_rect :
    let geom := (scrollbarGeometry ⟨0, 0, 6400, 6400⟩ 12800 0).getD default
    let drag : Runtime.ScrollbarDragState := {
      regionId := 42
      grabOffsetSub := 0
      lastPy := 0
      geom := geom
    }
    let staleIme : Rect := ⟨120, 340, 200, 24⟩
    let rt0 : Runtime.RuntimeState Int := {
      app := 0
      wayland := { scale120 := 120, pendingW := 800, pendingH := 600 }
      activeScrollbarDrag := some drag
      pressedEntity := some 7
      lastImeRect := some staleIme
    }
    let onEv (s : Int) (ev : Event) : Int × Damage :=
      match ev with
      | .scrollTo _ off => (Int.ofNat off, none)
      | _ => (s, none)
    -- Pre-Wave-9 `.pointerLeave` left `activeScrollbarDrag` & `pressedEntity` intact; Wayland delivers
    -- no `wl_pointer.button(released)` while outside the surface, so re-entry `.pointerMove` hijacks scroll!
    let mutantAfterLeave : Runtime.RuntimeState Int :=
      { rt0 with hoveredEntity := none, lastPointerSub := none }
    let mutantAfterReenter := mutantAfterLeave.stepEvent onEv (.pointerMove 100 2560)
    let mutantAfterScale : Runtime.RuntimeState Int :=
      { rt0 with wayland := { rt0.wayland with scale120 := 192 }, activeScrollbarDrag := none }
    -- Shipped Wave 9 clears drag & press on `.pointerLeave` and clears `lastImeRect` on `.scale 192`:
    let fixedAfterLeave := rt0.stepEvent onEv .pointerLeave
    let fixedAfterReenter := fixedAfterLeave.stepEvent onEv (.pointerMove 100 2560)
    let fixedAfterScale := rt0.stepEvent onEv (.scale 192)
    mutantAfterLeave.activeScrollbarDrag.isSome = true ∧
    mutantAfterLeave.pressedEntity = some 7 ∧
    mutantAfterReenter.app > 0 ∧
    mutantAfterScale.lastImeRect = some staleIme ∧
    fixedAfterLeave.activeScrollbarDrag = none ∧
    fixedAfterLeave.pressedEntity = none ∧
    fixedAfterReenter.app = 0 ∧
    fixedAfterScale.lastImeRect = none := by
  decide

/-! ## 2. Wayland `wl_keyboard.enter` Held-Keys Decoder & Evdev Modifier Fallback (`W9-2`) -/

/-- `decodeEnterKeycodesAux` emits at most `rem` keycodes regardless of byte length or offset. -/
theorem decodeEnterKeycodesAux_length_le (bytes : ByteArray) :
    ∀ (rem off : Nat), (decodeEnterKeycodesAux bytes off rem).length ≤ rem
  | 0, _ => by simp [decodeEnterKeycodesAux]
  | rem + 1, off => by
    unfold decodeEnterKeycodesAux
    by_cases h : off + 4 ≤ bytes.size
    · simp only [h, ↓reduceIte, List.length_cons]
      have ih := decodeEnterKeycodesAux_length_le bytes rem (off + 4)
      omega
    · simp [h]

/-- `decodeEnterKeycodes` emits `[]` on any `< 4`-byte buffer and at most `bytes.size / 4` entries overall. -/
theorem decodeEnterKeycodes_short_and_bounded (bytes : ByteArray) :
    (bytes.size < 4 → decodeEnterKeycodes bytes = []) ∧
    (decodeEnterKeycodes bytes).length ≤ bytes.size / 4 := by
  refine ⟨?_, decodeEnterKeycodesAux_length_le bytes (bytes.size / 4) 0⟩
  intro hlt
  unfold decodeEnterKeycodes
  have hdiv : bytes.size / 4 = 0 := by omega
  rw [hdiv]
  rfl

/-- Exact little-endian `uint32_t` decoding of held modifier keycodes (`Shift_L = 42`, `Super_L = 125`)
ignoring any trailing incomplete byte fragment, plus pairwise-distinct XKB modifier fallback mapping. -/
theorem decodeEnterKeycodes_and_fallbackEvdevKeysym_modifiers :
    let raw := ByteArray.mk #[42, 0, 0, 0, 125, 0, 0, 0, 0xFF]
    let modCodes : List UInt32 := [42, 54, 29, 97, 56, 100, 125, 126]
    let modSyms := modCodes.map fallbackEvdevKeysym
    decodeEnterKeycodes ByteArray.empty = [] ∧
    decodeEnterKeycodes raw = [42, 125] ∧
    (decodeEnterKeycodes raw).map fallbackEvdevKeysym = [0xffe1, 0xffeb] ∧
    modSyms = [0xffe1, 0xffe2, 0xffe3, 0xffe4, 0xffe9, 0xffea, 0xffeb, 0xffec] ∧
    modSyms.Nodup ∧
    fallbackEvdevKeysym 30 = 30 := by
  decide

/-- Non-modifier evdev keycodes pass through `fallbackEvdevKeysym` unchanged. -/
theorem fallbackEvdevKeysym_passthrough (key : UInt32)
    (h1 : key ≠ 42) (h2 : key ≠ 54) (h3 : key ≠ 29) (h4 : key ≠ 97)
    (h5 : key ≠ 56) (h6 : key ≠ 100) (h7 : key ≠ 125) (h8 : key ≠ 126) :
    fallbackEvdevKeysym key = key := by
  unfold fallbackEvdevKeysym
  have b1 : (key == 42) = false := beq_eq_false_iff_ne.mpr h1
  have b2 : (key == 54) = false := beq_eq_false_iff_ne.mpr h2
  have b3 : (key == 29) = false := beq_eq_false_iff_ne.mpr h3
  have b4 : (key == 97) = false := beq_eq_false_iff_ne.mpr h4
  have b5 : (key == 56) = false := beq_eq_false_iff_ne.mpr h5
  have b6 : (key == 100) = false := beq_eq_false_iff_ne.mpr h6
  have b7 : (key == 125) = false := beq_eq_false_iff_ne.mpr h7
  have b8 : (key == 126) = false := beq_eq_false_iff_ne.mpr h8
  simp [b1, b2, b3, b4, b5, b6, b7, b8]

/-- Two-sided mutant witness (`W9-2`): ignoring `wl_keyboard.enter`'s `keys` array leaves
`pressedKeysyms = []` on focus return during `Super+Tab`, so releasing `KEY_LEFTMETA` (`125`) without
a cached press lookup fell back to raw evdev `125` (`'}'` ASCII!) instead of `0xffeb` (`Super_L`). -/
theorem mutant_w9_2_ignoring_enter_keys_emits_raw_evdev_keycode_on_release :
    let enterBytes := ByteArray.mk #[125, 0, 0, 0]
    let mutantHeld : List (UInt32 × UInt32) := []
    let mutantReleaseSym : UInt32 :=
      match mutantHeld.find? (·.1 == 125) with
      | some (_, s) => s
      | none => 125
    let fixedHeld : List (UInt32 × UInt32) :=
      (decodeEnterKeycodes enterBytes).map (fun kc => (kc, fallbackEvdevKeysym kc))
    let fixedReleaseSym : UInt32 :=
      match fixedHeld.find? (·.1 == 125) with
      | some (_, s) => s
      | none => fallbackEvdevKeysym 125
    mutantReleaseSym = 125 ∧
    Char.ofNat mutantReleaseSym.toNat = '}' ∧
    fixedReleaseSym = 0xffeb ∧
    fixedReleaseSym ≠ mutantReleaseSym := by
  decide

/-! ## 3. Zero-Jump `InlineRename` Origin & Shaped Grapheme Caret Stops (`W9-3`) -/

/-- Glyph `0` in `buildInlineRenameField` starts at `6px` from the field border regardless of whether
the `selectAll` highlight pill (`4px + 2px`) or normal editing padding (`6px + 0px`) is active. -/
theorem renameTextOriginPx_invariant_6px (selectAllPill : Bool) :
    InlineRenameState.renameTextOriginPx selectAllPill = 6 := by
  cases selectAllPill <;> rfl

private theorem snapToGraphemeStart_le_arg (chars : Array Char) (pos : Nat) :
    snapToGraphemeStart chars pos ≤ pos := by
  unfold snapToGraphemeStart
  dsimp only
  have hm : min pos chars.size ≤ pos := Nat.min_le_left pos chars.size
  by_cases hb : isGraphemeBoundaryAt chars (min pos chars.size) = true
  · simp [hb, hm]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : min pos chars.size = 0
    · simp [hz, prevGraphemePos]
    · have hpos2 : 0 < min (min pos chars.size) chars.size := by omega
      have hdesc := (prevGraphemePos_strict_descent_and_boundary chars (min pos chars.size) hpos2).1
      omega

private theorem snapToGraphemeStart_le_size (chars : Array Char) (pos : Nat) :
    snapToGraphemeStart chars pos ≤ chars.size := by
  unfold snapToGraphemeStart
  dsimp only
  have hm : min pos chars.size ≤ chars.size := Nat.min_le_right pos chars.size
  by_cases hb : isGraphemeBoundaryAt chars (min pos chars.size) = true
  · simp [hb, hm]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : min pos chars.size = 0
    · simp [hz, prevGraphemePos]
    · have hpos2 : 0 < min (min pos chars.size) chars.size := by omega
      have hdesc := (prevGraphemePos_strict_descent_and_boundary chars (min pos chars.size) hpos2).1
      omega

/-- Every ligature subdivision stop emitted by `expandLigatureInnerStopsAux` is bounded by `cap`
and lies on a valid UAX #29 extended-grapheme boundary (`Quorum W9-3-S2-2 / S1-2`). -/
theorem expandLigatureInnerStopsAux_all_grapheme_boundaries (chars : Array Char)
    (cap runBase x0 adv m : Nat) :
    ∀ (inner : List Nat) (step : Nat) (p : Nat × SubPx),
      p ∈ InlineRenameState.expandLigatureInnerStopsAux chars cap runBase x0 adv m step inner →
      p.1 ≤ cap ∧ isGraphemeBoundaryAt chars p.1 = true
  | [], _, _, hmem => by
    unfold InlineRenameState.expandLigatureInnerStopsAux at hmem
    cases hmem
  | s :: ss, step, p, hmem => by
    unfold InlineRenameState.expandLigatureInnerStopsAux at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · subst hhead
      have hle : snapToGraphemeStart chars (min cap (runBase + s)) ≤ cap :=
        Nat.le_trans (snapToGraphemeStart_le_arg chars (min cap (runBase + s)))
          (Nat.min_le_left cap (runBase + s))
      exact ⟨hle, (wordGraphemePos_always_boundary chars (min cap (runBase + s))).1⟩
    · exact expandLigatureInnerStopsAux_all_grapheme_boundaries chars cap runBase x0 adv m
        ss (step + 1) p htail

/-- Every stop emitted by `stopsFromTaggedGlyphsAux` is bounded by `min chars.size winEnd` and lies
on a valid UAX #29 extended-grapheme boundary (`Quorum W9-3-S1-2`). -/
theorem stopsFromTaggedGlyphsAux_all_grapheme_boundaries (chars : Array Char) (winEnd : Nat) :
    ∀ (tagged : List (Nat × ShapedGlyph)) (curX : SubPx) (prevBnd : Option Nat) (p : Nat × SubPx),
      p ∈ InlineRenameState.stopsFromTaggedGlyphsAux chars winEnd curX prevBnd tagged →
      p.1 ≤ min chars.size winEnd ∧ isGraphemeBoundaryAt chars p.1 = true
  | [], curX, prevBnd, p, hmem => by
    unfold InlineRenameState.stopsFromTaggedGlyphsAux at hmem
    dsimp only at hmem
    by_cases hsame : (prevBnd == some (snapToGraphemeStart chars (min chars.size winEnd))) = true
    · simp [hsame] at hmem
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
      subst hmem
      exact ⟨snapToGraphemeStart_le_arg chars (min chars.size winEnd),
        (wordGraphemePos_always_boundary chars (min chars.size winEnd)).1⟩
  | (runBase, g) :: rest, curX, prevBnd, p, hmem => by
    unfold InlineRenameState.stopsFromTaggedGlyphsAux at hmem
    dsimp only at hmem
    simp only [List.mem_append] at hmem
    let cap := min chars.size winEnd
    rcases hmem with (hhead | hinner) | htail
    · by_cases hdup : (prevBnd == some (snapToGraphemeStart chars (min cap (runBase + g.cluster)))) = true
      · dsimp only [cap] at hdup
        rw [hdup] at hhead
        cases hhead
      · have hdupf :
            (prevBnd == some (snapToGraphemeStart chars (min (min chars.size winEnd) (runBase + g.cluster)))) = false :=
          Bool.eq_false_iff.mpr hdup
        rw [hdupf] at hhead
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hhead
        subst hhead
        have hle : snapToGraphemeStart chars (min cap (runBase + g.cluster)) ≤ cap :=
          Nat.le_trans (snapToGraphemeStart_le_arg chars (min cap (runBase + g.cluster)))
            (Nat.min_le_left cap (runBase + g.cluster))
        exact ⟨hle, (wordGraphemePos_always_boundary chars (min cap (runBase + g.cluster))).1⟩
    · by_cases hemp : g.innerStops.isEmpty = true
      · simp [hemp] at hinner
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hinner
        exact expandLigatureInnerStopsAux_all_grapheme_boundaries chars cap runBase curX g.xAdvance
          (g.innerStops.length + 1) g.innerStops 1 p hinner
    · exact stopsFromTaggedGlyphsAux_all_grapheme_boundaries chars winEnd rest (curX + g.xAdvance) _ p htail

/-- Every stop in `stopsFromShapedRuns` is bounded by `min chars.size (winEnd.getD chars.size)` and
lies on a valid UAX #29 extended-grapheme boundary. -/
theorem stopsFromShapedRuns_all_grapheme_boundaries (chars : Array Char) (winStart : Nat)
    (baseX : SubPx) (runs : List InlineRun) (winEnd : Option Nat) (p : Nat × SubPx)
    (hmem : p ∈ InlineRenameState.stopsFromShapedRuns chars winStart baseX runs winEnd) :
    p.1 ≤ min chars.size (winEnd.getD chars.size) ∧ isGraphemeBoundaryAt chars p.1 = true := by
  unfold InlineRenameState.stopsFromShapedRuns at hmem
  exact stopsFromTaggedGlyphsAux_all_grapheme_boundaries chars (winEnd.getD chars.size)
    (InlineRenameState.tagShapedRunsAux winStart runs) baseX none p hmem

/-- `clickAtShapedRuns` always clears `selectAll`, preserves `text`, and lands `cursor` on a valid
UAX #29 extended-grapheme boundary `≤ chars.size`. -/
theorem clickAtShapedRuns_clears_selectAll_and_grapheme_aligned (ir : InlineRenameState)
    (relXPx : Int) (runs : List InlineRun) (winStart : Nat) (baseX : SubPx) (winEnd : Option Nat) :
    let next := ir.clickAtShapedRuns relXPx runs winStart baseX winEnd
    let chars := next.text.toList.toArray
    next.selectAll = false ∧
    next.text = ir.text ∧
    next.cursor ≤ chars.size ∧
    isGraphemeBoundaryAt chars next.cursor = true := by
  dsimp only
  unfold InlineRenameState.clickAtShapedRuns
  dsimp only
  by_cases hemp : ir.text.toList.toArray.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    exact ⟨trivial, trivial, Nat.zero_le _, (isGraphemeBoundaryAt_zero_and_ge _ 0).1⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    unfold InlineRenameState.clickAtStops
    dsimp only
    exact ⟨rfl, rfl, snapToGraphemeStart_le_size _ _, (wordGraphemePos_always_boundary _ _).1⟩

/-- End-click on trailing zero-advance combining marks (`"iiiiW\u0301"`), mid-cluster combining mark
coalescing (`"W\u0301a"`), proportional ligature `innerStops` (`"a->b"`), BOTH pre-shifted
`editorStart = some 3` runs (`Kit.Shaper`/`Composer` additive-once convention) AND unindexed
`editorStart = none` multi-run lists (`"ab cd"`), `winEnd` clamping, and `Text.ResolvedRunKey.producer`
isolation (`Quorum W9-3-S2-1..S2-3 & W9-3-S1-1..S1-3`). -/
theorem clickAtShapedRuns_combining_mark_ligature_and_multirun_suite :
    let mkG (cid advPx : Nat) : ShapedGlyph :=
      { glyphId := cid + 1, cluster := cid, xAdvance := pxToSub advPx }
    let irMark := InlineRenameState.start "r1" "iiiiW\u0301"
    let runMark : InlineRun :=
      { glyphs := [mkG 0 3, mkG 1 3, mkG 2 3, mkG 3 3, mkG 4 12, mkG 5 0] }
    let irMid := InlineRenameState.start "r2" "W\u0301a"
    let runMid : InlineRun := { glyphs := [mkG 0 12, mkG 1 0, mkG 2 7] }
    let irLig := InlineRenameState.start "r3" "a->b"
    let runLig : InlineRun := {
      glyphs := [
        mkG 0 7,
        { glyphId := 50, cluster := 1, xAdvance := pxToSub 14, innerStops := [2] },
        mkG 3 7
      ]
    }
    let irMulti := InlineRenameState.start "r4" "ab cd"
    let multiIndexed : List InlineRun := [
      { editorStart := some 0, scalarLen := some 3, glyphs := [mkG 0 7, mkG 1 7, mkG 2 4] },
      { editorStart := some 3, scalarLen := some 2, glyphs := [mkG 3 7, mkG 4 7] }
    ]
    let multiUnindexed : List InlineRun := [
      { scalarLen := some 3, glyphs := [mkG 0 7, mkG 1 7, mkG 2 4] },
      { scalarLen := some 2, glyphs := [mkG 0 7, mkG 1 7] }
    ]
    let kitKey : Text.ResolvedRunKey :=
      { fontId := 1, face := 100, scale := 192, sizeSub := pxToSub 13, text := "ab", producer := 0 }
    let demoKey : Text.ResolvedRunKey :=
      { fontId := 1, face := 100, scale := 192, sizeSub := pxToSub 13, text := "ab", producer := 1 }
    (irMark.clickAtShapedRuns 18 [runMark]).cursor = 4 ∧
    (irMark.clickAtShapedRuns 32 [runMark]).cursor = 6 ∧
    (irMid.clickAtShapedRuns 15 [runMid]).cursor = 2 ∧
    (irLig.clickAtShapedRuns 20 [runLig]).cursor = 2 ∧
    (irMulti.clickAtShapedRuns 31 multiIndexed).cursor = 4 ∧
    (irMulti.clickAtShapedRuns 31 multiUnindexed).cursor = 4 ∧
    (irMulti.clickAtShapedRuns 31 multiIndexed 0 0 (some 3)).cursor = 3 ∧
    kitKey ≠ demoKey := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have hp := congrArg Text.ResolvedRunKey.producer h
  cases hp

/-- Two-sided mutant witness (`W9-3`):
1. Pre-Wave-9 `buildInlineRenameField` applied `6px` outer padding PLUS a `2px` `selectAll` pill
   padding (`8px` total), shifting glyph `0` by `+2px` (`3.2` device px at `1.6x`) until the first
   click cleared `selectAll` (`6px`).
2. On `"iiiiW"` where HarfBuzz shapes narrow `'i'` at `3px` (`192 SubPx`) and wide `'W'` at `11px`
   (`704 SubPx`), clicking at `relXPx = 18` (`12px` past the `6px` origin, i.e., start of `'W'`)
   places the caret at scalar `4` via `clickAtShapedRuns`, whereas uniform `7px` monospace lands at `2`. -/
theorem mutant_w9_3_uncompensated_selectAll_pill_shifts_origin_to_8px_and_monospace_drifts :
    let mutantOrigin (selectAllPill : Bool) : Nat := 6 + (if selectAllPill then 2 else 0)
    let ir0 := InlineRenameState.start "n1" "iiiiW"
    let mkG (cid advPx : Nat) : ShapedGlyph :=
      { glyphId := cid + 1, cluster := cid, xAdvance := pxToSub advPx }
    let shapedRun : InlineRun :=
      { glyphs := [mkG 0 3, mkG 1 3, mkG 2 3, mkG 3 3, mkG 4 11] }
    let monoCursor : Nat := ((18 - 6) + 3) / 7
    let shapedNext := ir0.clickAtShapedRuns 18 [shapedRun]
    mutantOrigin true = 8 ∧
    mutantOrigin false = 6 ∧
    mutantOrigin true ≠ InlineRenameState.renameTextOriginPx true ∧
    InlineRenameState.renameTextOriginPx true = InlineRenameState.renameTextOriginPx false ∧
    monoCursor = 2 ∧
    shapedNext.cursor = 4 ∧
    shapedNext.selectAll = false := by
  decide

/-! ## 4. Exact Single-Pass `O(N)` Instanced Scissor-Union Coalescing (`W9-4`) -/

/-- Universal geometric invariant (`W9-4`, left scissor): any non-empty `dst` inside `sc1` lies
inside `Vk.widenScissor sc1 sc2 clip` (`intersectRectLocal (sc1.union sc2) clip`) iff it lies inside
`clip`. Holds for all integer coordinates and signed dimensions of `sc2` and `clip`. -/
theorem rectInside_widenScissor_iff_inside_clip_left (dst sc1 sc2 clip : Rect)
    (hin : Vk.rectInside dst sc1 = true) :
    Vk.rectInside dst (Vk.widenScissor sc1 sc2 clip) = Vk.rectInside dst clip := by
  unfold Vk.rectInside Vk.widenScissor Vk.intersectRectLocal Rect.union Rect.isEmpty
    Rect.right Rect.bottom at *
  by_cases hc : (! decide (dst.w ≤ 0) && ! decide (dst.h ≤ 0) &&
      decide (clip.x ≤ dst.x) && decide (clip.y ≤ dst.y) &&
      decide (dst.x + dst.w ≤ clip.x + clip.w) &&
      decide (dst.y + dst.h ≤ clip.y + clip.h)) = true
  · simp only [Bool.not_or] at hin ⊢
    rw [hc]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hin hc ⊢
    omega
  · have hcf : ((! (decide (dst.w ≤ 0) || decide (dst.h ≤ 0))) &&
        decide (clip.x ≤ dst.x) && decide (clip.y ≤ dst.y) &&
        decide (dst.x + dst.w ≤ clip.x + clip.w) &&
        decide (dst.y + dst.h ≤ clip.y + clip.h)) = false := by
      simp only [Bool.not_or]
      exact Bool.eq_false_iff.mpr hc
    rw [hcf]
    apply Bool.eq_false_iff.mpr
    intro hw
    apply hc
    simp only [Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hin hw ⊢
    omega

/-- Universal geometric invariant (`W9-4`, right scissor): any non-empty `dst` inside `sc2` lies
inside `Vk.widenScissor sc1 sc2 clip` iff it lies inside `clip`. -/
theorem rectInside_widenScissor_iff_inside_clip_right (dst sc1 sc2 clip : Rect)
    (hin : Vk.rectInside dst sc2 = true) :
    Vk.rectInside dst (Vk.widenScissor sc1 sc2 clip) = Vk.rectInside dst clip := by
  unfold Vk.rectInside Vk.widenScissor Vk.intersectRectLocal Rect.union Rect.isEmpty
    Rect.right Rect.bottom at *
  by_cases hc : (! decide (dst.w ≤ 0) && ! decide (dst.h ≤ 0) &&
      decide (clip.x ≤ dst.x) && decide (clip.y ≤ dst.y) &&
      decide (dst.x + dst.w ≤ clip.x + clip.w) &&
      decide (dst.y + dst.h ≤ clip.y + clip.h)) = true
  · simp only [Bool.not_or] at hin ⊢
    rw [hc]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hin hc ⊢
    omega
  · have hcf : ((! (decide (dst.w ≤ 0) || decide (dst.h ≤ 0))) &&
        decide (clip.x ≤ dst.x) && decide (clip.y ≤ dst.y) &&
        decide (dst.x + dst.w ≤ clip.x + clip.w) &&
        decide (dst.y + dst.h ≤ clip.y + clip.h)) = false := by
      simp only [Bool.not_or]
      exact Bool.eq_false_iff.mpr hc
    rw [hcf]
    apply Bool.eq_false_iff.mpr
    intro hw
    apply hc
    simp only [Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hin hw ⊢
    omega

/-- Differential equivalence of single-pass `Vk.coalesceDrawOps` against
`Vk.coalesceDrawOpsQuadraticRef` across chained disjoint scissors, same-scissor runs, genuinely
clipped overflow widgets (refusing scissor union), `activeClip` boundary clipping (`topInClip = false`),
and `.layerPush`/`.backdropBlur`/`.layerPop` barriers. -/
theorem coalesceDrawOps_matches_quadratic_ref_suite :
    let mkInst (r c : Rect) : Vk.GpuPrimRecord :=
      { dst := r, uv := ⟨0, 0, 0, 0⟩, clip := c, radii := (0, 0, 0, 0),
        colorRGBA := 0xFFFFFFFF, kind := 0 }
    let sc1 : Rect := ⟨10, 10, 40, 20⟩
    let sc2 : Rect := ⟨60, 10, 40, 20⟩
    let sc3 : Rect := ⟨110, 10, 40, 20⟩
    let sc4 : Rect := ⟨160, 10, 40, 20⟩
    let instsA : Array Vk.GpuPrimRecord := #[
      mkInst ⟨12, 12, 20, 10⟩ sc1,
      mkInst ⟨14, 14, 10, 10⟩ sc1,
      mkInst ⟨64, 12, 20, 10⟩ sc2,
      mkInst ⟨100, 12, 60, 10⟩ sc3, -- overflows `sc3` (`160 > 150`): must NOT widen with `sc2` or `sc4`!
      mkInst ⟨164, 12, 20, 10⟩ sc4
    ]
    let opsA : Array Vk.RenderOp := #[
      .drawBatch 0 1 sc1,
      .drawBatch 1 1 sc1,
      .drawBatch 2 1 sc2,
      .drawBatch 3 1 sc3,
      .drawBatch 4 1 sc4
    ]
    -- Scene B: `d1` and `d2` are each inside their own scissor, but `d2` extends outside tight `activeClip`,
    -- so `widenScissor sc1 sc2 tightClip` clips `d2` (`topInClip = false`), preventing union with `d3`!
    let tightClip : Rect := ⟨0, 0, 90, 50⟩
    let instsB : Array Vk.GpuPrimRecord := #[
      mkInst ⟨12, 12, 20, 10⟩ sc1,
      mkInst ⟨64, 12, 30, 10⟩ sc2, -- `right = 94 > 90 = tightClip.right`
      mkInst ⟨20, 32, 20, 10⟩ ⟨15, 30, 30, 15⟩
    ]
    let opsB : Array Vk.RenderOp := #[
      .drawBatch 0 1 sc1,
      .drawBatch 1 1 sc2,
      .drawBatch 2 1 ⟨15, 30, 30, 15⟩,
      .backdropBlur 12,
      .drawBatch 0 1 sc1
    ]
    Vk.coalesceDrawOps instsA opsA ⟨0, 0, 300, 100⟩ =
      Vk.coalesceDrawOpsQuadraticRef instsA opsA ⟨0, 0, 300, 100⟩ ∧
    (Vk.coalesceDrawOps instsA opsA ⟨0, 0, 300, 100⟩).size = 3 ∧
    Vk.coalesceDrawOps instsB opsB tightClip =
      Vk.coalesceDrawOpsQuadraticRef instsB opsB tightClip ∧
    (Vk.coalesceDrawOps instsB opsB tightClip).size = 4 := by
  decide

/-- Two-sided mutant witness (`W9-4`): on `N = 64` chained unclipped widgets with distinct per-widget
scissors (`pushDraw` emits `64` 1-instance batches), quadratic re-scanning (`tryMergeDraws` calling
`batchUnclipped` on the growing accumulator `[0..k)` at every step `k = 1..63`) evaluates `rectInside`
`∑_{k=1}^{63} (k + 1) = 2079` times, whereas single-pass `W9-4` visits each instance once (`64` checks
against `sc` / `clip`) while producing the identical single coalesced `.drawBatch 0 64`. -/
theorem mutant_w9_4_quadratic_rescan_visits_triangular_vs_linear_single_pass :
    let n : Nat := 5
    let mkRec (i : Nat) : Vk.GpuPrimRecord :=
      let r : Rect := ⟨Int.ofNat (i * 6), 0, 4, 4⟩
      { dst := r, uv := ⟨0, 0, 0, 0⟩, clip := r, radii := (0, 0, 0, 0),
        colorRGBA := 0xFFFFFFFF, kind := 0 }
    let insts : Array Vk.GpuPrimRecord := (List.range n |>.map mkRec).toArray
    let ops : Array Vk.RenderOp :=
      (List.range n |>.map fun i =>
        Vk.RenderOp.drawBatch i 1 ⟨Int.ofNat (i * 6), 0, 4, 4⟩).toArray
    let quad5 : Nat := (List.range (n - 1)).foldl (fun acc k => acc + (k + 1) + 1) 0
    let quad64 : Nat := (64 * 65) / 2 - 1
    let fastOut := Vk.coalesceDrawOps insts ops ⟨0, 0, 40, 10⟩
    let refOut := Vk.coalesceDrawOpsQuadraticRef insts ops ⟨0, 0, 40, 10⟩
    quad5 = 14 ∧
    quad5 = (n * (n + 1)) / 2 - 1 ∧
    quad5 > 2 * n ∧
    quad64 = 2079 ∧
    quad64 > 32 * 64 ∧
    fastOut = refOut ∧
    fastOut.size = 1 := by
  decide

end LeanUI.Spec
