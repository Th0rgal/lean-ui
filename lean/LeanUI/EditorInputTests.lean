import LeanUI.Widgets.Composer
import LeanUI.WebView.Session
import LeanUI.Kit.CommandPalette

namespace LeanUI
open Widgets WebView Kit.CommandPalette

def editorInputSelfTest : IO Unit := do
  let check (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)
  let glyph (cluster x : Nat) (adv : SubPx := 640) (innerStops : List Nat := []) : PositionedGlyph :=
    { glyph := { glyphId := 1, cluster, xAdvance := adv, innerStops }, relX := x, relY := 0, color := 0 }
  let lines : List WrappedLine :=
    [{ glyphs := [glyph 0 0, glyph 1 640 1280 [2]], widthSub := 1920, heightSub := 1024 },
     { glyphs := [glyph 3 0], widthSub := 640, ySub := 1024, heightSub := 1024 }]
  let rows := editorRows lines 4
  check (rows[0]!.stops == [(0,0),(1,640),(2,1280)]) "wrapped ligature scalar or boundary ownership"
  check ((selectionRectsForRows rows 1 3).map (·.w) == [1280]) "soft wrap omitted trailing glyph"
  check ((selectionRectsForRows rows 2 4).map (·.w) == [640,640]) "wrapped selection width"
  let word : ComposerBuffer := { text := "abc " }
  let wordRows := editorRows [{ glyphs := [glyph 0 0, glyph 1 640, glyph 2 1280, glyph 3 1920], widthSub := 2560, heightSub := 1024 }] 4
  check ((word.doubleClickAt wordRows 1900 10).selectedText == "abc") "word lost its last half glyph"
  check ((word.doubleClickAt wordRows 1920 10).selectedText == " ") "space hit the previous word"
  let broken : ComposerBuffer := { text := "abc\nx" }
  let hard := editorRows [{ glyphs := [glyph 0 0, glyph 1 640, glyph 2 1280], widthSub := 1920, heightSub := 1024, hardBreakAfter := true },
                           { glyphs := [glyph 4 0], widthSub := 640, heightSub := 1024, ySub := 1024 }] 5
  check ((broken.doubleClickAt hard 3000 10).selectedText == "abc") "newline treated as a glyph"
  for (anchor, caret) in [(1,3),(3,1)] do
    let b : ComposerBuffer := { text := "aé文z", selectionAnchor := some anchor, cursorOffset := caret }
    check (b.surroundingUtf8 == (b.text, if caret == 1 then 1 else 6, if anchor == 1 then 1 else 6)) "UTF-8 selection direction"
    let wide := { b with text := "éabc文", selectionAnchor := some (if anchor == 1 then 1 else 4), cursorOffset := if caret == 1 then 1 else 4 }
    check ((wide.applyImeBatch 2 3 "Y" "").text == "Y") "IME must count bytes outside the selection"
    let pending := b.applyImeBatch 0 0 "" "候"
    check (pending.text == b.text && pending.hasSelection) "preedit consumed selection"
    check ((b.deleteSelectionOrAround 1 1).text == "az") "selection deletion crossed its endpoints"
    let extra := if caret == 1 then pending.applyImeBatch 1 0 "X" "" else pending.applyImeBatch 0 1 "X" ""
    check (extra.text == (if caret == 1 then "Xz" else "aX") && extra.undo.text == b.text)
      "IME surrounding deletion and selection must be one replacement"
    for edited in [b.insertText "X", pending.applyImeBatch 0 0 "X" ""] do
      check (edited.text == "aXz" && edited.cursorOffset == 2 && edited.selectionAnchor.isNone) "replace selection"
      let undone := edited.selectAll.undo
      check (undone.text == b.text && undone.selectionAnchor.isNone && undone.imePreeditOffset == undone.cursorOffset) "undo left a selection"
      let redone := undone.selectAll.redo
      check (redone.text == "aXz" && redone.selectionAnchor.isNone && redone.imePreeditOffset == redone.cursorOffset) "redo left a selection"
  let fresh : HybridInputSession := {}
  let (down, _) := fresh.onPointerButton 800 120 true 200 640 0 true
  let (both, _) := down.onPointerButton 800 120 true 200 20000 0 true 0x111
  let (held, _) := both.onPointerButton 800 120 true 200 20000 0 false 0x111
  check (held.grab == some .sidebar && (held.onPointerButton 800 120 true 200 20000 0 false).1.grab.isNone)
    "secondary release lost the original grab"
  check ((fresh.onPointerButton 800 120 true 200 12800 0 true 0x111).2 != .divider) "secondary divider grab"
  let drag := (fresh.onPointerButton 800 120 true 200 12800 0 true).1
  let chord := (drag.onPointerButton 800 120 true 200 12800 0 true 0x111).1
  check (drag.grab == some .divider && (chord.onPointerButton 800 120 true 200 12800 0 false).1.grab != some .divider)
    "secondary held the divider after primary release"
  let pal : PaletteState := { isOpen := true, selectedIdx := 2 }
  let partialStep := pal.onScroll 10 1
  check (partialStep.selectedIdx == 2 && (partialStep.onScroll 10 (-1)) == pal) "palette lost opposing subpixels"
  check ((partialStep.onScroll 10 (42 * 64 - 1)).selectedIdx == 3) "palette lost fractional motion"
  check ((pal.onScroll 10 (-2 * 42 * 64)).selectedIdx == 0) "palette multi-row scroll"
  for key in [0xff52, 0xff54, 0xff57] do
    check ((partialStep.onKey #[] key 0).1.scrollRemainder == 0) "keyboard inherited wheel remainder"
  check ((pal.onScroll 3 1).scrollRemainder == 0 && (pal.onScroll 3 (-6000)).scrollRemainder == 0)
    "clamped wheel left outward remainder"
end LeanUI
