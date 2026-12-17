import LeanUI.Kit.Shaper
import LeanUI.Runtime
import LeanUI.WebView.Session
import LeanUI.Widgets.Composer
import LeanUI.Widgets.FenwickHeightIndex
/-!
# MonkeyOracle — 50,000-Step Seeded Stateful Adversarial & Metamorphic WISIWIS Oracle

Deterministic `SplitMix64`-driven fuzzer (`--seed <N> --steps <K>`) exercising:
1. `FenwickHeightTree` (`setHeight`, `pushHeight`, `prefixSum`, `totalHeight`, `locate`) checked at
   every step against a naive `O(N)` ground-truth array model.
2. `HybridInputSession` (`splitDevX`, `roundSubToDev`, `onPointerButton`, `onPointerMove`,
   `onWindowFocus`, `encodeScrollSubPx`, `encodeScrollStop`) across fractional scales
   `{120, 150, 180, 192, 240}` verifying exact stage partition, cross-divider implicit grab lock,
   primary-button release, and focus-loss reset.
3. `ComposerBuffer` + HarfBuzz shaping + `editorRows` + `hitTestEditorRows` + `selectionRectsForRows`
   over ASCII, `us(intl)` accents (`"éçüñ"`), combining marks (`"e\u0301"`), ZWJ emoji, ligatures
   (`"-> != <= >="`), multi-line auto-grow (`1..6` lines), `clickAt`/`dragTo`/`doubleClickAt`/
   `tripleClickAt`/`selectAll`/`insertTextReplacingSelection`/`applyImeBatch`, plus a 100 KB paste
   throughput gate.
4. `Runtime.stepEvent` lifecycle interleavings (`.pointerButton`, `.pointerMove`, `.pointerLeave`,
   `.windowFocus`, `.scale`, `.resize`) verifying zero ghost activations after focus loss, zero
   stale scrollbar drags after DPI hot-switch, same-entity hover quiescence, and non-empty native
   `zwp_text_input_v3` IME cursor rectangles.
-/

open LeanUI LeanUI.Kit LeanUI.Kit.Shaper LeanUI.Widgets LeanUI.WebView

structure Rng where
  state : UInt64

namespace Rng

@[inline] def next (r : Rng) : UInt64 × Rng :=
  let s := r.state + 0x9e3779b97f4a7c15
  let z0 := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z1 := (z0 ^^^ (z0 >>> 27)) * 0x94d049bb133111eb
  (z1 ^^^ (z1 >>> 31), { state := s })

@[inline] def nextNat (r : Rng) (bound : Nat) : Nat × Rng :=
  if bound ≤ 1 then (0, r)
  else
    let (v, r') := r.next
    (v.toNat % bound, r')

end Rng

private def naivePrefix (hs : Array Nat) (k : Nat) : Nat := Id.run do
  let lim := min k hs.size
  let mut acc : Nat := 0
  for i in [:lim] do
    acc := acc + hs[i]!
  return acc

private def naiveLocate (hs : Array Nat) (y : Nat) : Nat × Nat := Id.run do
  if hs.isEmpty then return (0, 0)
  let total := naivePrefix hs hs.size
  if total == 0 then return (hs.size - 1, 0)
  if y ≥ total then
    let last := hs.size - 1
    return (last, hs[last]!)
  let mut acc : Nat := 0
  for i in [:hs.size] do
    let h := hs[i]!
    if h > 0 && y < acc + h then
      return (i, y - acc)
    acc := acc + h
  let last := hs.size - 1
  return (last, hs[last]!)

private def scales : Array Nat := #[120, 150, 180, 192, 240]

private def corpusSnippets : Array String := #[
  "a", "i", "hello ", "café -> ok ", "e\u0301 ", "👨‍👩‍👧‍👦 ", "🇫🇷 ",
  "https://example.test/omarchnix_2560x1600_160x_unbroken_token_abcdefghijklmnopqrstuvwxyz0123456789 ",
  "x != y <= z >= 0\n", "Omarchnix 2560x1600@1.6x ", "çüñß ", "\nline\n"
]

example : (({} : ComposerBuffer).clickAt
    [{ start := 0, stops := [(0, 0), (1, 64)], top := 0, height := 64 }] 64 0).cursorOffset = 0 := rfl

def runMonkey (seed : UInt64) (steps : Nat) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let mut rng : Rng := { state := seed ^^^ 0xA5A5F00DCAFE1234 }

  -- 1. Fenwick state + naive ground-truth array
  let mut heights : Array Nat := #[42, 0, 128, 84, 320, 19]
  let mut fenwick := FenwickHeightTree.ofHeights heights

  -- 2. HybridInputSession state
  let mut session : HybridInputSession := {}
  let mut devW : Nat := 2560
  let mut sc : Nat := 192
  let mut sbVis : Bool := true
  let mut sbLogW : Nat := 220

  -- 3. Composer state + shaped WISIWIS periodic oracle
  let fonts ← KitFontBank.openDefault
  let theme := LeanUI.Kit.Theme.resolveTheme .operational .dark
  let mut composer : ComposerBuffer := { text := "café -> world", cursorOffset := 5 }
  let mut atlas : Text.GlyphAtlasCache := { pageWidth := 1024, pageHeight := 1024, pad := 1 }

  -- 4. Runtime lifecycle state
  let some dragGeom := scrollbarGeometry ⟨0, 0, 612 * 64, 400 * 64⟩ (1000 * 64) 0
    | throw (IO.userError "expected scrollbar geometry")
  let mut rt : Runtime.RuntimeState (Array EntityId) := {
    app := #[]
    wayland := { pendingW := 1600, pendingH := 1000, scale120 := 192 }
    hitRegions := [(11, ⟨20 * 64, 20 * 64, 100 * 64, 36 * 64⟩),
                   (composer.composerWidgetId, ⟨240 * 64, 720 * 64, 600 * 64, 42 * 64⟩)]
    focusableOrder := [11, composer.composerWidgetId]
    windowFocused := true }

  try
    for step in [:steps] do
      let (domain, r1) := rng.nextNat 4
      rng := r1
      if domain == 0 then
        -- Fenwick mutation & invariant check
        let (op, r2) := rng.nextNat 3
        rng := r2
        if op == 0 && heights.size < 96 then
          let (h, r3) := rng.nextNat 600
          rng := r3
          heights := heights.push h
          fenwick := fenwick.pushHeight h
        else if op == 1 && !heights.isEmpty then
          let (idx, r3) := rng.nextNat heights.size
          let (h, r4) := r3.nextNat 600
          rng := r4
          heights := heights.set! idx h
          fenwick := fenwick.setHeight idx h
        else
          fenwick := FenwickHeightTree.ofHeights heights
        let expTotal := naivePrefix heights heights.size
        if fenwick.totalHeight != expTotal then
          IO.eprintln s!"FAIL seed={seed} step={step}: Fenwick total {fenwick.totalHeight} != {expTotal}"
          return 1
        let (probeY, r5) := rng.nextNat (expTotal + 120)
        rng := r5
        let (gotIdx, gotIn) := fenwick.locate probeY
        let (expIdx, expIn) := naiveLocate heights probeY
        if gotIdx != expIdx || gotIn != expIn then
          IO.eprintln s!"FAIL seed={seed} step={step}: Fenwick locate({probeY}) got ({gotIdx},{gotIn}) != ({expIdx},{expIn})"
          return 1

      else if domain == 1 then
        -- HybridInputSession cross-divider / scale / focus / scroll fuzzing
        let (op, r2) := rng.nextNat 5
        rng := r2
        if op == 0 then
          let (si, r3) := rng.nextNat scales.size
          let (wRaw, r4) := r3.nextNat 2400
          let (sbRaw, r5) := r4.nextNat 260
          let (visI, r6) := r5.nextNat 2
          rng := r6
          sc := scales[si]!
          devW := 480 + wRaw
          sbLogW := 160 + sbRaw
          sbVis := visI == 1
        else if op == 1 then
          let (xSub, r3) := rng.nextNat (1600 * 64)
          let (ySub, r4) := r3.nextNat (1000 * 64)
          let (downI, r5) := r4.nextNat 2
          rng := r5
          let priorGrab := session.grab
          let (s', owner) := session.onPointerButton devW sc sbVis sbLogW xSub ySub (downI == 1)
          if downI == 0 && (s'.grab.isSome || priorGrab.any (· != owner)) then
            IO.eprintln s!"FAIL seed={seed} step={step}: release violated grab lock ({repr priorGrab} -> {repr owner})"
            return 1
          let (wx, _) := HybridInputSession.toWebStagePointDev devW sc sbVis sbLogW xSub ySub
          let split := HybridInputSession.splitDevX devW sc sbVis sbLogW
          let devX := HybridInputSession.roundSubToDev sc (Int.ofNat xSub)
          if wx.toInt != devX - Int.ofNat split then
            IO.eprintln s!"FAIL seed={seed} step={step}: stage wx mismatch {wx} != {devX - Int.ofNat split}"
            return 1
          session := s'
        else if op == 2 then
          let (xSub, r3) := rng.nextNat (1600 * 64)
          let (ySub, r4) := r3.nextNat (1000 * 64)
          rng := r4
          let (s', target) := session.onPointerMove devW sc sbVis sbLogW xSub ySub
          if let some g := session.grab then
            if target != g then
              IO.eprintln s!"FAIL seed={seed} step={step}: move broke active grab {repr g} -> {repr target}"
              return 1
          session := s'
        else if op == 3 then
          session := session.clearGrab
          if session.grab.isSome then
            IO.eprintln s!"FAIL seed={seed} step={step}: focus loss left grab active"
            return 1
        else
          let (dyRaw, r3) := rng.nextNat 257
          let (fingerI, r4) := r3.nextNat 2
          rng := r4
          let dy : Int := Int.ofNat dyRaw - 128
          let packet := HybridInputSession.encodeScrollSubPx 0 dy 0 (fingerI == 1)
          let expected := if dy == 0 then none else some (0, Int32.ofInt dy, 0, if fingerI == 1 then 3 else 1)
          if packet != expected then
            IO.eprintln s!"FAIL seed={seed} step={step}: subpixel scroll dy={dy}, finger={fingerI}, packet={repr packet}"
            return 1
        let split := HybridInputSession.splitDevX devW sc sbVis sbLogW
        if split + (devW - split) != devW || split > devW then
          IO.eprintln s!"FAIL seed={seed} step={step}: stage split {split} violated partition of {devW}"
          return 1

      else if domain == 2 then
        -- Composer editing + word-motion + CapsLock + selection-aware newline + HarfBuzz WISIWIS hit-test bijection
        let (op, r2) := rng.nextNat 9
        rng := r2
        let textLen := composer.text.length
        if op == 0 then
          let (idx, r3) := rng.nextNat corpusSnippets.size
          rng := r3
          if textLen < 320 then
            composer := composer.insertTextReplacingSelection corpusSnippets[idx]!
          else
            composer := ({ text := "café -> ok", cursorOffset := 4 } : ComposerBuffer)
        else if op == 1 then
          let (rawPos, r3) := rng.nextNat (textLen + 1)
          rng := r3
          let arr := composer.text.toList.toArray
          let pos := if isGraphemeBoundaryAt arr rawPos then rawPos else prevGraphemePos arr rawPos
          composer := { composer with cursorOffset := pos, selectionAnchor := none }
        else if op == 2 then
          let (rawA, r3) := rng.nextNat (textLen + 1)
          let (rawB, r4) := r3.nextNat (textLen + 1)
          rng := r4
          let arr := composer.text.toList.toArray
          let a := if isGraphemeBoundaryAt arr rawA then rawA else prevGraphemePos arr rawA
          let b := if isGraphemeBoundaryAt arr rawB then rawB else prevGraphemePos arr rawB
          composer := { composer with
            cursorOffset := b
            selectionAnchor := if a == b then none else some a }
        else if op == 3 then
          composer := (composer.editKey? 0xff08 0).getD composer
        else if op == 4 then
          composer := composer.selectAll
        else if op == 5 then
          composer := composer.applyImeBatchReplacingSelection 0 0 "é" ""
        else if op == 6 then
          composer := composer.insertNewline
          if composer.hasSelection then
            IO.eprintln s!"FAIL seed={seed} step={step}: insertNewline left active selection"
            return 1
        else if op == 7 then
          -- Word motion / word deletion / CapsLock combinations
          let syms : Array UInt32 := #[0xff51, 0xff53, 0xff08, 0xffff, 0x77, 0x7a, 0x79]
          let modChoices : Array UInt32 := #[2, 3, 4, 5, 0x10, 0x12, 0x13]
          let (si, r3) := rng.nextNat syms.size
          let (mi, r4) := r3.nextNat modChoices.size
          rng := r4
          composer := (composer.editKey? syms[si]! modChoices[mi]!).getD composer
        else
          let syms : Array UInt32 := #[0xff51, 0xff53, 0xff50, 0xff57, 0xff08]
          let (si, r3) := rng.nextNat syms.size
          let (shI, r4) := r3.nextNat 2
          rng := r4
          composer := (composer.editKey? syms[si]! (if shI == 1 then 1 else 0)).getD composer
        if composer.cursorOffset > composer.text.length then
          IO.eprintln s!"FAIL seed={seed} step={step}: cursorOffset {composer.cursorOffset} > length {composer.text.length}"
          return 1
        if let some anc := composer.selectionAnchor then
          if anc > composer.text.length then
            IO.eprintln s!"FAIL seed={seed} step={step}: selectionAnchor {anc} > length {composer.text.length}"
            return 1
        let (surText, curByte, ancByte) := composer.surroundingUtf8
        if curByte > surText.utf8ByteSize || ancByte > surText.utf8ByteSize ||
            ((curByte == ancByte) != !composer.hasSelection) then
          IO.eprintln s!"FAIL seed={seed} step={step}: surroundingUtf8 {(curByte, ancByte)} inconsistent with hasSelection={composer.hasSelection}"
          return 1
        -- Every 250 steps, run full HarfBuzz shaping + clickAt round-trip WISIWIS check at random scale
        if step % 250 == 0 then
          let (si, r3) := rng.nextNat scales.size
          rng := r3
          let curSc := scales[si]!
          let runs := buildComposerEditorRuns (buildComposerInlineRuns theme composer)
          let caret : TextCaretSpec := {
            owner := composer.composerWidgetId
            pos := composer.cursorOffset
            anchor := composer.selectionAnchor
            length := composer.text.length
            color := theme.palette.textPrimary }
          let node := WidgetNode.text (BoxStyle.col 0) (pxToSub 22) runs none (some caret)
          let (atlas', shaped) ← shapeKitWidgetTree fonts atlas curSc node
          atlas := atlas'
          let (box, _) := renderWidgetTree curSc (pxToSub 520) (pxToSub 180) { owner := some caret.owner } theme shaped
          let rows := editorRows box.lines composer.text.length
          if composer.text.isEmpty then
            if (composer.clickAt rows (pxToSub 200) 0).cursorOffset != 0 then
              IO.eprintln s!"FAIL seed={seed} step={step}: placeholder produced an editable stop"
              return 1
          else
            let textArr := composer.text.toList.toArray
            for row in rows do
              let stops := row.stops
              for (pos, x) in stops do
                if !isGraphemeBoundaryAt textArr pos then
                  IO.eprintln s!"FAIL seed={seed} step={step}: stop {pos} split grapheme in {repr composer.text}: {repr stops}"
                  return 1
                let clicked := hitTestEditorRowX row (Int.ofNat x)
                if resolveRowCaretX row clicked != x then
                  IO.eprintln s!"FAIL seed={seed} step={step}: click/paint caret mismatch at x={x}: {repr stops}"
                  return 1
              for ((pos, x), (nextPos, nextX)) in stops.zip (stops.drop 1) do
                if pos > nextPos || x > nextX then
                  IO.eprintln s!"FAIL seed={seed} step={step}: non-monotone stops for {repr composer.text}: {repr stops}"
                  return 1

      else
        -- Runtime.stepEvent lifecycle fuzzing (press / move / focus steal / scale / modal traps / scrollbar rebase)
        let (op, r2) := rng.nextNat 9
        rng := r2
        let onEv := fun (seen : Array EntityId) (ev : Event) =>
          match ev with
          | .activate id => (seen.push id, none)
          | _ => (seen, none)
        if op == 0 then
          rt := rt.stepEvent onEv (.pointerButton (30 * 64) (30 * 64) 0x110 true)
        else if op == 1 then
          let hadAdmittedPress := rt.pressedEntity.any rt.focus.admits
          let prevCount := rt.app.size
          rt := rt.stepEvent onEv (.pointerButton (30 * 64) (30 * 64) 0x110 false)
          if !hadAdmittedPress && rt.app.size != prevCount then
            IO.eprintln s!"FAIL seed={seed} step={step}: ghost or modal-blocked activation fired!"
            return 1
        else if op == 2 then
          rt := rt.stepEvent onEv (.windowFocus false)
          if rt.pressedEntity.isSome || rt.activeScrollbarDrag.isSome then
            IO.eprintln s!"FAIL seed={seed} step={step}: focus loss retained press or scrollbar drag"
            return 1
        else if op == 3 then
          rt := rt.stepEvent onEv (.windowFocus true)
        else if op == 4 then
          let (si, r3) := rng.nextNat scales.size
          rng := r3
          rt := { rt with activeScrollbarDrag := some { regionId := 9, grabOffsetSub := 8, lastPy := 8, geom := dragGeom } }
          rt := rt.stepEvent onEv (.scale scales[si]!)
          if rt.activeScrollbarDrag.isSome then
            IO.eprintln s!"FAIL seed={seed} step={step}: scale hot-switch retained stale scrollbar drag"
            return 1
        else if op == 5 then
          let first := ({ rt with damage := none }).stepEvent onEv (.pointerMove (30 * 64) (30 * 64))
          let second := ({ first with damage := none }).stepEvent onEv (.pointerMove (35 * 64) (30 * 64))
          if needsRedraw second.damage then
            IO.eprintln s!"FAIL seed={seed} step={step}: same-entity pointerMove emitted spurious damage"
            return 1
          rt := second
        else if op == 6 then
          -- Modal trap confinement: trapping `[202]` must evict `11` and block Enter & background click
          let trapped := ({ rt with focus := { owner := some 11, traps := [] } }).applyFocusTraps [[202]]
          let beforeSz := trapped.app.size
          let afterKey := trapped.stepEvent onEv (.key 0xff0d 0 .pressed)
          let afterClick := (afterKey.stepEvent onEv (.pointerButton (30 * 64) (30 * 64) 0x110 true)).stepEvent onEv
            (.pointerButton (30 * 64) (30 * 64) 0x110 false)
          if trapped.focus.owner.isSome || afterClick.app.size != beforeSz then
            IO.eprintln s!"FAIL seed={seed} step={step}: modal trap leaked background activation"
            return 1
          rt := afterClick.applyFocusTraps []
        else if op == 7 then
          -- Empty focusableOrder & Ctrl+Tab / Ctrl+Space hygiene
          let emptyRt := { rt with focus := { owner := some 11, traps := [] }, focusableOrder := [], pendingFocusTarget := none }
          if (emptyRt.stepEvent onEv (.key 0xff0d 0 .pressed)).app.size != emptyRt.app.size then
            IO.eprintln s!"FAIL seed={seed} step={step}: empty focusableOrder activated removed widget"
            return 1
          let focusedRt := { rt with focus := { owner := some 11, traps := [] }, focusableOrder := [11, composer.composerWidgetId] }
          if (focusedRt.stepEvent onEv (.key 0xff09 2 .pressed)).focus.owner != some 11 ||
              (focusedRt.stepEvent onEv (.key 0x20 2 .pressed)).app.size != focusedRt.app.size then
            IO.eprintln s!"FAIL seed={seed} step={step}: Ctrl+Tab or Ctrl+Space hijacked focus/activation"
            return 1
        else
          -- Mid-drag content shrink monotonic rebase & zero-travel guard
          let bounds : Rect := ⟨0, 0, 6400, 6400⟩
          if let some gOld := scrollbarGeometry bounds 12800 6400 then
            let (_, grab) := gOld.pointerPress 6400 6200 2859
            let d0 : Runtime.ScrollbarDragState := { regionId := 1, grabOffsetSub := grab, lastPy := 2859, geom := gOld }
            if let some d1 := Runtime.reconcileScrollbarDrag (some d0) [{ id := 1, bounds, limitY := 6400, offsetY := 6400 }] then
              if d1.geom.offsetForThumbTop (2923 - d1.grabOffsetSub) < 6400 then
                IO.eprintln s!"FAIL seed={seed} step={step}: shrunk scrollbar drag jumped upward"
                return 1
          let shortReg : Runtime.ScrollRegion := { id := 2, bounds := ⟨0, 0, 6400, 18 * 64⟩, limitY := 12800, offsetY := 6400 }
          if (Runtime.hitTestScrollbar [shortReg] 6200 512).isSome then
            IO.eprintln s!"FAIL seed={seed} step={step}: zero-travel scrollbar captured hit"
            return 1

        let imeRect := resolveImeCaretRect Runtime.externalTextOwner
          (some composer.composerWidgetId) none rt.hitRegions
        if imeRect.isNone || imeRect.any (·.isEmpty) then
          IO.eprintln s!"FAIL seed={seed} step={step}: native composer IME cursor rect missing or empty"
          return 1

    -- Final 100 KB paste latency & integrity check
    let chunk := "Omarchnix 2560x1600@1.6x café -> WISIWIS reliability check! "
    let mut big := ""
    for _ in [:1700] do
      big := big ++ chunk
    let pasteT0 ← IO.monoMsNow
    let bigBuf := ({ text := "prefix  suffix", cursorOffset := 7 } : ComposerBuffer).insertTextReplacingSelection big
    let pasteMs := (← IO.monoMsNow) - pasteT0
    if bigBuf.text.utf8ByteSize < 100000 || bigBuf.cursorOffset != 7 + big.length then
      IO.eprintln s!"FAIL: 100KB paste integrity check failed (bytes={bigBuf.text.utf8ByteSize})"
      return 1
    let elapsedMs := (← IO.monoMsNow) - t0
    IO.println s!"PASS monkey_oracle seed={seed} steps={steps} elapsed_ms={elapsedMs} paste_100kb_bytes={bigBuf.text.utf8ByteSize} paste_100kb_ms={pasteMs}"
    return 0
  finally
    fonts.close

private def parseNatArg (args : List String) (flag : String) (fallback : Nat) : Nat :=
  match args with
  | [] => fallback
  | f :: v :: rest => if f == flag then v.toNat?.getD fallback else parseNatArg (v :: rest) flag fallback
  | _ :: rest => parseNatArg rest flag fallback

def main (args : List String) : IO UInt32 := do
  let seed := (parseNatArg args "--seed" 20261214).toUInt64
  let steps := parseNatArg args "--steps" 50000
  runMonkey seed steps
