import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.V2Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
/-!
# LeanUI.Widgets.Composer — Multi-Line Composer Buffer, Undo/Redo, IME Preedit, Attachments & Drag-Drop (`0` FFI)

Pure multi-line composer state machine and widget builder supporting:
- `ComposerBuffer` with cursor character offset, bounded undo/redo stack (`maxUndoDepth`),
  and Wayland `zwp-text-input-v3` IME preedit span (`imePreeditOffset`, `imePreeditLen`, `imePreeditText`)
- Atomic `applyImeBatch` matching `Event.imeBatch` protocol order (`delBefore`/`delAfter`, `commit`, `preedit`)
- Attachment chips (`ComposerAttachment`) with focusable remove buttons and drag-and-drop hover state (`dragHoverActive`)
- Focusable `WidgetNode` builder with `Kernel.focusBorder`
-/
namespace LeanUI.Widgets

/-- Scroll routing ID. Pointer and keyboard focus belong to the enclosing composer. -/
def composerViewportId : WidgetId := 973

/-- Snapshot of the editable text and cursor offset stored on the undo/redo stacks. -/
structure ComposerSnapshot where
  text : String
  cursorOffset : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Attachment chip attached to a composer message draft. -/
structure ComposerAttachment where
  id : Nat
  fileName : String
  mimeType : String := "text/plain"
  sizeBytes : Nat := 0
  removeButtonId : Option WidgetId := none
  deriving DecidableEq, Repr, Inhabited

/-- Multi-line composer state with cursor offset, bounded undo/redo stacks, IME preedit span,
attachment chips, and drag-and-drop hover indicator. -/
structure ComposerBuffer where
  text : String := ""
  cursorOffset : Nat := 0
  /-- Optional selection anchor (Unicode scalar offset); active range when `≠ some cursorOffset`. -/
  selectionAnchor : Option Nat := none
  /-- Optional IME preedit cursor scalar offset (`none` = end of `imePreeditText`). -/
  imeCursorScalar : Option Nat := none
  /-- Maximum visible lines in pill mode before vertical scrolling takes over (`1` = fixed 42px pill). -/
  maxPillLines : Nat := 5
  wheelTop : Option SubPx := none
  preferredX : Option SubPx := none
  undoStack : List ComposerSnapshot := []
  redoStack : List ComposerSnapshot := []
  maxUndoDepth : Nat := 64
  imePreeditOffset : Nat := 0
  imePreeditLen : Nat := 0
  imePreeditText : String := ""
  attachments : List ComposerAttachment := []
  dragHoverActive : Bool := false
  composerWidgetId : WidgetId := 1
  sendButtonId : Option WidgetId := some 2
  attachButtonId : Option WidgetId := some 3
  /-- A running turn exposes Stop even with an empty follow-up draft. -/
  isRunning : Bool := false
  placeholder : String := "Reply to mission or press Tab to cycle focus..."
  deriving DecidableEq, Repr, Inhabited

namespace ComposerBuffer

/-- Clamp `cursorOffset` into `[0, text.length]`. -/
@[inline] def clampCursor (text : String) (off : Nat) : Nat :=
  min off text.length

/-- Ordered `(selMin, selMax)` scalar range when a non-empty selection is active. -/
def selectionRange? (buf : ComposerBuffer) : Option (Nat × Nat) :=
  match buf.selectionAnchor with
  | none => none
  | some rawAnc =>
    let anc := clampCursor buf.text rawAnc
    let cur := clampCursor buf.text buf.cursorOffset
    if anc == cur then none else some (min anc cur, max anc cur)

/-- True iff `selectionAnchor` spans at least one scalar relative to `cursorOffset`. -/
@[inline] def hasSelection (buf : ComposerBuffer) : Bool :=
  buf.selectionRange?.isSome

/-- Tail-recursive UTF-8 `String.Pos.Raw` stepper (100% kernel-reducible & compiles to a C `goto` loop). -/
def advancePosByScalarsAux (s : String) (endBytes : Nat) (pos : String.Pos.Raw) : Nat → String.Pos.Raw
  | 0 => pos
  | k + 1 =>
    if pos.byteIdx < endBytes then
      advancePosByScalarsAux s endBytes (pos.next s) k
    else pos

/-- Advance a UTF-8 `String.Pos.Raw` by `count` Unicode scalars without allocating `List Char`. -/
@[inline] def advancePosByScalars (s : String) (start : String.Pos.Raw) (count : Nat) : String.Pos.Raw :=
  advancePosByScalarsAux s s.utf8ByteSize start count

/-- UTF-8 byte position of Unicode scalar index `scalarIdx` (`0` heap allocations). -/
@[inline] def bytePosOfScalar (s : String) (scalarIdx : Nat) : String.Pos.Raw :=
  advancePosByScalarsAux s s.utf8ByteSize ⟨0⟩ scalarIdx

/-- Splice `ins` over scalar range `[lo, hi)` in `s` in one UTF-8 pass (`0` `List Char` cells). -/
def utf8SpliceScalars (s : String) (lo hi : Nat) (ins : String) : String :=
  let endPos : String.Pos.Raw := ⟨s.utf8ByteSize⟩
  let pLo := bytePosOfScalar s lo
  let pHi := if hi ≤ lo then pLo else advancePosByScalars s pLo (hi - lo)
  String.Pos.Raw.extract s ⟨0⟩ pLo ++ ins ++ String.Pos.Raw.extract s pHi endPos

/-- Substring currently selected in `buf` (`""` when no non-empty selection is active). -/
def selectedText (buf : ComposerBuffer) : String :=
  match buf.selectionRange? with
  | none => ""
  | some (lo, hi) =>
    let pLo := bytePosOfScalar buf.text lo
    let pHi := advancePosByScalars buf.text pLo (hi - lo)
    String.Pos.Raw.extract buf.text pLo pHi

/-- Clear any active selection without moving `cursorOffset`. -/
@[inline] def clearSelection (buf : ComposerBuffer) : ComposerBuffer :=
  { buf with selectionAnchor := none }

/-- Select the entire committed text (`anchor = 0, cursor = text.length`). -/
def selectAll (buf : ComposerBuffer) : ComposerBuffer :=
  if buf.text.isEmpty then { buf with selectionAnchor := none, cursorOffset := 0 }
  else
    { buf with
      selectionAnchor := some 0
      cursorOffset := buf.text.length
      imePreeditOffset := buf.text.length
      preferredX := none }

/-- Visible text with any active IME preedit spliced at the clamped cursor offset. -/
def displayText (buf : ComposerBuffer) : String :=
  if buf.imePreeditText.isEmpty then buf.text
  else
    let cur := clampCursor buf.text buf.cursorOffset
    utf8SpliceScalars buf.text cur cur buf.imePreeditText

/-- Record the current `(text, cursorOffset)` onto `undoStack` (bounded by `maxUndoDepth`) and clear `redoStack`. -/
def pushUndoSnapshot (buf : ComposerBuffer) : ComposerBuffer :=
  let snap : ComposerSnapshot := { text := buf.text, cursorOffset := buf.cursorOffset }
  let nextUndo := (snap :: buf.undoStack).take (max 1 buf.maxUndoDepth)
  { buf with undoStack := nextUndo, redoStack := [] }

/-- Replace the range around the caret as one undoable edit. Counts are Unicode scalars. -/
private def replaceAroundCursor (buf : ComposerBuffer) (delBefore delAfter : Nat)
    (inserted : String) : ComposerBuffer :=
  let cur := clampCursor buf.text buf.cursorOffset
  let start := cur - delBefore
  let stop := min buf.text.length (cur + delAfter)
  if inserted.isEmpty && start == stop then buf
  else
    let chars := buf.text.toList
    let nextCursor := start + inserted.length
    { buf.pushUndoSnapshot with
      text := String.ofList (chars.take start ++ inserted.toList ++ chars.drop stop)
      wheelTop := none
      preferredX := none
      cursorOffset := nextCursor
      imePreeditOffset := nextCursor
      imePreeditLen := 0
      imePreeditText := "" }

/-- Insert committed UTF-8 text at the caret. -/
def insertText (buf : ComposerBuffer) (inserted : String) : ComposerBuffer :=
  if inserted.isEmpty then buf else buf.replaceAroundCursor 0 0 inserted

/-- Delete Unicode scalars on either side of the caret. -/
def deleteAroundCursor (buf : ComposerBuffer) (delBefore delAfter : Nat) : ComposerBuffer :=
  buf.replaceAroundCursor delBefore delAfter ""

/-- Set or clear the active IME preedit composition string at `cursorOffset`. -/
def setPreedit (buf : ComposerBuffer) (preedit : String) : ComposerBuffer :=
  let cur := clampCursor buf.text buf.cursorOffset
  if preedit.isEmpty && buf.imePreeditText.isEmpty then buf
  else if buf.imePreeditText == preedit && buf.imePreeditOffset == cur then buf else
  { buf with
    wheelTop := none
    preferredX := none
    imePreeditOffset := cur
    imePreeditLen := preedit.length
    imePreeditText := preedit }

/-- Number of complete Unicode scalars covered by a Wayland UTF-8 byte count. -/
private def coveredChars (bytes : Nat) (chars : List Char) : Nat := Id.run do
  let mut remaining := bytes
  let mut count := 0
  for c in chars do
    if remaining < c.utf8Size then break
    remaining := remaining - c.utf8Size
    count := count + 1
    if remaining == 0 then break
  return count

/-- Apply an atomic `zwp-text-input-v3` `done` batch in protocol order:
1. Delete `delBefore` / `delAfter` around cursor
2. Commit `commitStr`
3. Show `preeditStr` at the updated cursor position. -/
def applyImeBatch (buf : ComposerBuffer) (delBefore delAfter : Nat)
    (commitStr preeditStr : String) : ComposerBuffer :=
  let edited := if delBefore == 0 && delAfter == 0 then buf.insertText commitStr else
    let chars := buf.text.toList
    let cur := clampCursor buf.text buf.cursorOffset
    buf.replaceAroundCursor (coveredChars delBefore (chars.take cur).reverse)
      (coveredChars delAfter (chars.drop cur)) commitStr
  edited.setPreedit preeditStr

/-- Undo the most recent edit, pushing the current state onto `redoStack` and clearing selection. -/
def undo (buf : ComposerBuffer) : ComposerBuffer :=
  match buf.undoStack with
  | [] => buf
  | prev :: restUndo =>
    let curSnap : ComposerSnapshot := { text := buf.text, cursorOffset := buf.cursorOffset }
    let nextRedo := (curSnap :: buf.redoStack).take (max 1 buf.maxUndoDepth)
    { buf with
      selectionAnchor := none
      wheelTop := none
      preferredX := none
      text := prev.text
      cursorOffset := clampCursor prev.text prev.cursorOffset
      undoStack := restUndo
      redoStack := nextRedo
      imePreeditLen := 0
      imePreeditText := "" }

/-- Redo the most recently undone edit, pushing the current state back onto `undoStack` and clearing selection. -/
def redo (buf : ComposerBuffer) : ComposerBuffer :=
  match buf.redoStack with
  | [] => buf
  | next :: restRedo =>
    let curSnap : ComposerSnapshot := { text := buf.text, cursorOffset := buf.cursorOffset }
    let nextUndo := (curSnap :: buf.undoStack).take (max 1 buf.maxUndoDepth)
    { buf with
      selectionAnchor := none
      wheelTop := none
      preferredX := none
      text := next.text
      cursorOffset := clampCursor next.text next.cursorOffset
      undoStack := nextUndo
      redoStack := restRedo
      imePreeditLen := 0
      imePreeditText := "" }

/-- Insert text, replacing the active selection as one undoable edit if a selection is active. -/
def insertTextReplacingSelection (buf : ComposerBuffer) (inserted : String) : ComposerBuffer :=
  match buf.selectionRange? with
  | none =>
    if inserted.isEmpty then buf.clearSelection
    else
      let cur := clampCursor buf.text buf.cursorOffset
      let nextCur := cur + inserted.length
      { buf.pushUndoSnapshot with
        text := utf8SpliceScalars buf.text cur cur inserted
        selectionAnchor := none
        wheelTop := none
        preferredX := none
        cursorOffset := nextCur
        imePreeditOffset := nextCur
        imePreeditLen := 0
        imePreeditText := "" }
  | some (lo, hi) =>
    let nextCur := lo + inserted.length
    { buf.pushUndoSnapshot with
      text := utf8SpliceScalars buf.text lo hi inserted
      selectionAnchor := none
      wheelTop := none
      preferredX := none
      cursorOffset := nextCur
      imePreeditOffset := nextCur
      imePreeditLen := 0
      imePreeditText := "" }

/-- Delete the active selection if present, otherwise delete `(delBefore, delAfter)` around caret. -/
def deleteSelectionOrAround (buf : ComposerBuffer) (delBefore delAfter : Nat) : ComposerBuffer :=
  match buf.selectionRange? with
  | some (lo, hi) =>
    { buf.pushUndoSnapshot with
      text := utf8SpliceScalars buf.text lo hi ""
      selectionAnchor := none
      wheelTop := none
      preferredX := none
      cursorOffset := lo
      imePreeditOffset := lo
      imePreeditLen := 0
      imePreeditText := "" }
  | none =>
    let cur := clampCursor buf.text buf.cursorOffset
    let lo := cur - delBefore
    let hi := min buf.text.length (cur + delAfter)
    if lo == hi then buf
    else
      { buf.pushUndoSnapshot with
        text := utf8SpliceScalars buf.text lo hi ""
        selectionAnchor := none
        wheelTop := none
        preferredX := none
        cursorOffset := lo
        imePreeditOffset := lo
        imePreeditLen := 0
        imePreeditText := "" }

/-- Apply an atomic `zwp-text-input-v3` `done` batch, replacing any active selection first when
    `delBefore == 0 && delAfter == 0` and commit/preedit text is non-empty (`Quorum Q5-5`). -/
def applyImeBatchReplacingSelection (buf : ComposerBuffer) (delBefore delAfter : Nat)
    (commitStr preeditStr : String) : ComposerBuffer :=
  if delBefore == 0 && delAfter == 0 && buf.hasSelection then
    if !commitStr.isEmpty then
      (buf.insertTextReplacingSelection commitStr).setPreedit preeditStr
    else if !preeditStr.isEmpty then
      (buf.deleteSelectionOrAround 0 0).setPreedit preeditStr
    else
      buf
  else if delBefore == 0 && delAfter == 0 then
    (buf.insertTextReplacingSelection commitStr).setPreedit preeditStr
  else
    (buf.applyImeBatch delBefore delAfter commitStr preeditStr).clearSelection

/-- Map a display-space scalar index (which includes spliced `imePreeditText`) back to a committed
    buffer scalar index without splitting an active IME composition (`Quorum Q3`). -/
def displayToCommittedScalar (buf : ComposerBuffer) (dispPos : Nat) : Nat :=
  if buf.imePreeditText.isEmpty then clampCursor buf.text dispPos
  else
    let cur := clampCursor buf.text buf.cursorOffset
    let preLen := buf.imePreeditText.length
    if dispPos ≤ cur then dispPos
    else if dispPos ≥ cur + preLen then clampCursor buf.text (dispPos - preLen)
    else cur

/-- Place or extend (`shiftHeld = true`) the caret/selection at content-relative `(relXSub, relYSub)`
    against laid-out `EditorRow`s (`Bug L6` cure). -/
def clickAt (buf : ComposerBuffer) (rows : List EditorRow)
    (relXSub relYSub : Int) (shiftHeld : Bool := false) : ComposerBuffer :=
  if buf.text.isEmpty && buf.imePreeditText.isEmpty then
    { buf with cursorOffset := 0, selectionAnchor := none, preferredX := none }
  else
    let rawPos := hitTestEditorRows rows relXSub relYSub
    let pos := buf.displayToCommittedScalar rawPos
    let cur := clampCursor buf.text buf.cursorOffset
    let nextAnc :=
      if shiftHeld then
        let a := buf.selectionAnchor.map (clampCursor buf.text) |>.getD cur
        if a == pos then none else some a
      else none
    { buf with
      cursorOffset := pos
      imePreeditOffset := pos
      selectionAnchor := nextAnc
      preferredX := none }

/-- Extend pointer drag selection from the press anchor to `(relXSub, relYSub)`. -/
def dragTo (buf : ComposerBuffer) (rows : List EditorRow) (relXSub relYSub : Int) : ComposerBuffer :=
  if buf.text.isEmpty then buf
  else
    let cur := clampCursor buf.text buf.cursorOffset
    let anc := buf.selectionAnchor.map (clampCursor buf.text) |>.getD cur
    let pos := buf.displayToCommittedScalar (hitTestEditorRows rows relXSub relYSub)
    { buf with
      cursorOffset := pos
      imePreeditOffset := pos
      selectionAnchor := if anc == pos then some anc else some anc
      preferredX := none }

/-- Select the word (or contiguous whitespace/punctuation span) under `(relXSub, relYSub)`. -/
def doubleClickAt (buf : ComposerBuffer) (rows : List EditorRow) (relXSub relYSub : Int) :
    ComposerBuffer := Id.run do
  if buf.text.isEmpty then return buf
  let chars := buf.text.toList.toArray
  let n := chars.size
  let hit := min (n - 1) (buf.displayToCommittedScalar (hitTestEditorRows rows relXSub relYSub))
  let cls := LeanUI.isWordChar chars[hit]!
  let mut lo := hit
  while lo > 0 && LeanUI.isWordChar chars[lo - 1]! == cls && chars[lo - 1]! != '\n' do
    lo := lo - 1
  let mut hi := hit + 1
  while hi < n && LeanUI.isWordChar chars[hi]! == cls && chars[hi]! != '\n' do
    hi := hi + 1
  return {
    buf with
    selectionAnchor := if lo == hi then none else some lo
    cursorOffset := hi
    imePreeditOffset := hi
    preferredX := none }

/-- Select the logical line (`'\n'`-delimited) under `(relXSub, relYSub)` on triple-click. -/
def tripleClickAt (buf : ComposerBuffer) (rows : List EditorRow) (relXSub relYSub : Int) :
    ComposerBuffer := Id.run do
  if buf.text.isEmpty then return buf
  let chars := buf.text.toList.toArray
  let n := chars.size
  let hit := min n (buf.displayToCommittedScalar (hitTestEditorRows rows relXSub relYSub))
  let mut lo := min hit n
  while lo > 0 && chars[lo - 1]! != '\n' do
    lo := lo - 1
  let mut hi := min hit n
  while hi < n && chars[hi]! != '\n' do
    hi := hi + 1
  if hi < n && chars[hi]! == '\n' then hi := hi + 1
  return {
    buf with
    selectionAnchor := if lo == hi then none else some lo
    cursorOffset := hi
    imePreeditOffset := hi
    preferredX := none }

/-- Edit an active text field using XKB navigation, `Ctrl/Alt` word motion & word deletion,
    `Shift`-selection, and CapsLock-clean modifier masking (`maskKeyMods`). Leave IME
    preedit to the input method until it commits or cancels. -/
def editKey? (buf : ComposerBuffer) (key mods : UInt32)
    (rows : List EditorRow := []) : Option ComposerBuffer := Id.run do
  if !buf.imePreeditText.isEmpty then return none
  let kmods := maskKeyMods mods
  let shiftHeld := (kmods &&& 1) != 0
  let ctrlHeld := (kmods &&& 2) != 0
  let altHeld := (kmods &&& 4) != 0
  let logoHeld := (kmods &&& 8) != 0
  let primaryHeld := (ctrlHeld || logoHeld) && !altHeld
  let wordMod := (ctrlHeld || altHeld) && !logoHeld
  let plainNav := !ctrlHeld && !altHeld && !logoHeld
  let lower := if 0x41 ≤ key && key ≤ 0x5a then key + 0x20 else key
  if primaryHeld && !shiftHeld then
    if lower == 0x7a then return some buf.undo
    if lower == 0x79 then return some buf.redo
    if lower == 0x61 then return some buf.selectAll
  if primaryHeld && shiftHeld && lower == 0x7a then return some buf.redo
  let cur := clampCursor buf.text buf.cursorOffset
  let len := buf.text.length
  let withMoved (pos : Nat) (keepGoal : Option SubPx := none) : ComposerBuffer :=
    let nextAnc :=
      if shiftHeld then
        let a := buf.selectionAnchor.map (clampCursor buf.text) |>.getD cur
        if a == pos then none else some a
      else none
    { buf with
      cursorOffset := pos
      imePreeditOffset := pos
      selectionAnchor := nextAnc
      preferredX := keepGoal
      wheelTop := none }
  -- Readline / GTK `Ctrl+W` deletes previous grapheme-aligned word (or active selection).
  let charsArr := buf.text.toList.toArray
  if ctrlHeld && !altHeld && !logoHeld && !shiftHeld && lower == 0x77 then
    if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
    if cur == 0 then return some buf
    let prev := prevWordGraphemePos charsArr cur
    let endCur := snapToGraphemeEnd charsArr cur
    return some (buf.deleteSelectionOrAround (cur - prev) (endCur - cur))
  if key == 0xff08 then
    if wordMod && !shiftHeld then
      if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
      if cur == 0 then return some buf
      let prev := prevWordGraphemePos charsArr cur
      let endCur := snapToGraphemeEnd charsArr cur
      return some (buf.deleteSelectionOrAround (cur - prev) (endCur - cur))
    if plainNav then
      if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
      if cur == 0 then return some buf
      let prev := prevGraphemePos charsArr cur
      let endCur := snapToGraphemeEnd charsArr cur
      return some (buf.deleteSelectionOrAround (cur - prev) (endCur - cur))
    return none
  if key == 0xffff then
    if wordMod && !shiftHeld then
      if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
      if cur == len then return some buf
      let startCur := snapToGraphemeStart charsArr cur
      let nxt := nextWordGraphemePos charsArr cur
      return some (buf.deleteSelectionOrAround (cur - startCur) (nxt - cur))
    if plainNav then
      if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
      if cur == len then return some buf
      let startCur := snapToGraphemeStart charsArr cur
      let nxt := nextGraphemePos charsArr cur
      return some (buf.deleteSelectionOrAround (cur - startCur) (nxt - cur))
    return none
  if wordMod && (key == 0xff51 || key == 0xff53) then
    let pos := if key == 0xff51 then prevWordGraphemePos charsArr cur else nextWordGraphemePos charsArr cur
    return some (withMoved pos)
  if ctrlHeld && !altHeld && !logoHeld && (key == 0xff50 || key == 0xff57) then
    return some (withMoved (if key == 0xff50 then 0 else len))
  if !plainNav then return none
  if (key == 0xff52 || key == 0xff54) && !rows.isEmpty then
    if len == 0 then return some (buf.clearSelection)
    let i := editorRowIndex rows cur
    let row := rows[i]!
    let closest (points : List (Nat × Nat)) (goal : Nat) :=
      let distance (x : Nat) := max x goal - min x goal
      points.foldl (fun best p => if distance p.1 < distance best.1 then p else best)
        (points.headD (0, 0))
    let goal := buf.preferredX.getD (closest row.stops cur).2
    let j := if key == 0xff52 then i - 1 else min (i + 1) (rows.length - 1)
    let pos := if i == j then (if key == 0xff52 then 0 else len) else
      (closest (rows[j]!.stops.map Prod.swap) goal).2
    let pos := min len pos
    return some (withMoved pos (some goal))
  if !shiftHeld then
    if let some (lo, hi) := buf.selectionRange? then
      if key == 0xff51 then return some (withMoved lo)
      if key == 0xff53 then return some (withMoved hi)
  let pos ← match key with
    | 0xff51 => pure (prevGraphemePos charsArr cur)
    | 0xff53 => pure (nextGraphemePos charsArr cur)
    | 0xff50 =>
      let lineStart := cur - ((buf.text.toList.take cur).reverse.takeWhile (· != '\n')).length
      pure (snapToGraphemeEnd charsArr lineStart)
    | 0xff57 =>
      let searchFrom := snapToGraphemeStart charsArr cur
      let rawEnd := searchFrom + ((buf.text.toList.drop searchFrom).takeWhile (· != '\n')).length
      pure (snapToGraphemeStart charsArr rawEnd)
    | _ => return none
  return some (withMoved pos)

/-- Attach a file/payload chip to the composer buffer. -/
def addAttachment (buf : ComposerBuffer) (att : ComposerAttachment) : ComposerBuffer :=
  { buf with attachments := buf.attachments ++ [att], dragHoverActive := false }

/-- Remove an attachment chip by `id`. -/
def removeAttachment (buf : ComposerBuffer) (attId : Nat) : ComposerBuffer :=
  { buf with attachments := buf.attachments.filter (fun a => a.id != attId) }

/-- Update drag-and-drop hover state. -/
@[inline] def setDragHover (buf : ComposerBuffer) (hover : Bool) : ComposerBuffer :=
  { buf with dragHoverActive := hover }

/-- Surrounding text for `zwp_text_input_v3_set_surrounding_text`: returns `(text, cursorByte, anchorByte)`
    computed in one zero-allocation UTF-8 pass (`cursorByte ≠ anchorByte` iff a selection is active). -/
def surroundingUtf8 (buf : ComposerBuffer) : String × Nat × Nat :=
  let cur := clampCursor buf.text buf.cursorOffset
  let anc := buf.selectionAnchor.map (clampCursor buf.text) |>.getD cur
  let lo := min cur anc
  let hi := max cur anc
  let pLo := bytePosOfScalar buf.text lo
  let pHi := if hi == lo then pLo else advancePosByScalars buf.text pLo (hi - lo)
  let curByte := if cur ≤ anc then pLo.byteIdx else pHi.byteIdx
  let ancByte := if cur ≤ anc then pHi.byteIdx else pLo.byteIdx
  (buf.text, curByte, ancByte)

private def cursorLineColAux (s : String) (endBytes : Nat) (pos : String.Pos.Raw)
    (line col : Nat) : Nat → Nat × Nat
  | 0 => (line, col)
  | rem + 1 =>
    if pos.byteIdx < endBytes then
      if pos.get s == '\n' then
        cursorLineColAux s endBytes (pos.next s) (line + 1) 0 rem
      else
        cursorLineColAux s endBytes (pos.next s) line (col + 1) rem
    else (line, col)

/-- `(line, column)` of the caret in one zero-allocation UTF-8 pass. Both are 0-based Unicode-scalar offsets. -/
def cursorLineCol (buf : ComposerBuffer) : Nat × Nat :=
  cursorLineColAux buf.text buf.text.utf8ByteSize ⟨0⟩ 0 0 buf.cursorOffset

private def lineCountAux (s : String) (endBytes : Nat) (pos : String.Pos.Raw)
    (acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel + 1 =>
    if pos.byteIdx < endBytes then
      let nextAcc := if pos.get s == '\n' then acc + 1 else acc
      lineCountAux s endBytes (pos.next s) nextAcc fuel
    else acc

/-- Number of lines in the buffer in one zero-allocation UTF-8 pass, counting a trailing newline as an extra empty line. -/
def lineCount (buf : ComposerBuffer) : Nat :=
  if buf.text.isEmpty then 1
  else lineCountAux buf.text buf.text.utf8ByteSize ⟨0⟩ 1 buf.text.utf8ByteSize

/-- Insert a newline at the caret (replacing any active selection) as one undoable edit. -/
def insertNewline (buf : ComposerBuffer) : ComposerBuffer :=
  buf.insertTextReplacingSelection "\n"

end ComposerBuffer

/-- Deterministic fallback `InlineRun` synthesizer for composer text, IME preedit, and chips.
    Groups extended grapheme clusters (`isGraphemeBoundaryAt`) under their base scalar `cluster`
    while keeping one `ShapedGlyph` per `Char` so `shapeKitWidgetTree` reconstructs `txt` intact. -/
@[inline] def composerSynthRun (style : TextStyle) (text : String) : InlineRun :=
  let charAdv : SubPx := max (6 * subPerPx) (style.sizeSub / 2)
  let cs := text.toList
  let arr := cs.toArray
  let glyphs : List ShapedGlyph :=
    cs.mapIdx fun idx c =>
      let isBase := isGraphemeBoundaryAt arr idx
      { glyphId := c.toNat
        cluster := if isBase then idx else prevGraphemePos arr idx
        xAdvance := if isBase then charAdv else 0
        isBreakOpportunity := c == ' '
        isHardBreak := c == '\n' }
  { scalarLen := some cs.length, glyphs := glyphs, style := style,
    allowBreakAfter := true, hardBreakAfter := false, isSynthetic := true }

/-- Keep explicit line breaks and word boundaries through native font shaping without splitting
    a space from any trailing combining marks (`" \u0301"`, `Quorum Q6-5`). -/
private def composerTextRuns (style : TextStyle) (text : String) : List InlineRun := Id.run do
  let arr := text.toList.toArray
  let n := arr.size
  let mut out := #[]
  let mut word := ""
  for idx in [0 : n] do
    let ch := arr[idx]!
    if ch == '\n' then
      out := out.push { (composerSynthRun style word) with hardBreakAfter := true }
      word := ""
    else
      word := word.push ch
      if ch == ' ' && isGraphemeBoundaryAt arr (idx + 1) then
        out := out.push (composerSynthRun style word)
        word := ""
  if !word.isEmpty then out := out.push (composerSynthRun style word)
  return out.toList

/-- Build styled `InlineRun`s for a `ComposerBuffer`, highlighting the active IME preedit span
with an underline and accent color when `imePreeditLen > 0`. -/
def buildComposerInlineRuns (theme : Theme) (buf : ComposerBuffer)
    (overrideRuns : List InlineRun := []) : List InlineRun :=
  if !overrideRuns.isEmpty then overrideRuns
  else
    let pal := theme.palette
    if buf.text.isEmpty && buf.imePreeditText.isEmpty then
      let phStyle : TextStyle := { (Theme.bodyText theme) with
        color := if theme.isDark then 0x676767FF else 0xA3A29CFF }
      [composerSynthRun phStyle buf.placeholder]
    else if buf.imePreeditText.isEmpty then
      -- Preserve word boundaries when the caret moves inside a soft-wrapped word.
      composerTextRuns (Theme.bodyText theme) buf.text
    else
      let chars := buf.text.toList
      let cur := ComposerBuffer.clampCursor buf.text buf.cursorOffset
      let beforeStr := String.ofList (chars.take cur)
      let afterStr := String.ofList (chars.drop cur)
      let bodyStyle := Theme.bodyText theme
      let preeditStyle : TextStyle := {
        bodyStyle with
        color := pal.accent
        underline := true
      }
      let beforeRun := composerTextRuns bodyStyle beforeStr
      let preeditRun := composerTextRuns preeditStyle buf.imePreeditText
      let afterRun := composerTextRuns bodyStyle afterStr
      beforeRun ++ preeditRun ++ afterRun

/-- Index editor inline runs with monotonically increasing logical scalar `editorStart` / `cluster`
offsets using `r.effectiveScalarLen` (preserving multi-char ligature counts, `Bug L5` cure),
appending an empty trailing line when the text ends with a hard line break. -/
def buildComposerEditorRuns (rs : List InlineRun) : List InlineRun := Id.run do
  let mut start := 0
  let mut indexed := #[]
  for r in rs do
    let glyphs :=
      if r.editorStart.isSome then r.glyphs
      else r.glyphs.map fun g =>
        { g with cluster := start + g.cluster, innerStops := g.innerStops.map (start + ·) }
    let sLen := r.effectiveScalarLen
    indexed := indexed.push { r with editorStart := some start, scalarLen := some sLen, glyphs }
    start := start + sLen + (if r.hardBreakAfter then 1 else 0)
  let out := indexed.toList
  -- A final newline opens an empty editing line anchored at `start`.
  match out.getLast? with
  | some r =>
    if r.hardBreakAfter then
      out ++ [{ r with editorStart := some start, scalarLen := some 0, glyphs := [] }]
    else out
  | none => []

/-- Build an attachment chip widget for a single `ComposerAttachment`. -/
def buildAttachmentChipWidget (theme : Theme) (att : ComposerAttachment) : WidgetNode :=
  let pal := theme.palette
  let chipW : SubPx := pxToSub (max 96 (att.fileName.length * 7 + 36))
  let chipH : SubPx := pxToSub 24
  let lblStyle := Theme.secondaryText theme
  let rawChip : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row (pxToSub 4)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 8) (pxToSub 3))
        |>.withFixedSize chipW chipH)
      pal.surface
      (CornerRadii.uniform theme.radiusSm)
      (BorderStyle.uniform theme.borderWidth pal.border)
      [WidgetNode.text
        (BoxStyle.row 0 |>.withFixedSize (chipW - pxToSub 16) (pxToSub 16))
        theme.typo.lineTight
        [composerSynthRun lblStyle ("📎 " ++ att.fileName)]]
      att.removeButtonId
  match att.removeButtonId with
  | some wid => WidgetNode.focusable wid rawChip
  | none => rawChip

/-- Build the composer dock (`availW x composerH`): optional attachment chips above a pill-shaped
editor centred in a column of at most `748 px`, as `.dock > .col > .composer` in the SolidJS
desktop. The pill holds the round attach button, the text and the send button. -/
def buildComposerWidget (theme : Theme) (availW composerH : SubPx)
    (buf : ComposerBuffer) (overrideRuns : List InlineRun := []) (controls : Option WidgetNode := none) (newAgentHeader : Option WidgetNode := none) (voice : Option WidgetNode := none)
    (attachActive : Bool := false) (underLabels : Option (String × String × String × String × String) := none)
    (focused : Bool := false) : WidgetNode :=
  let pal := theme.palette
  let tall := newAgentHeader.isSome
  let colW : SubPx := if tall then min (pxToSub 608) (availW - pxToSub 32) else min (pxToSub 748) (availW - pxToSub 68)
  let isRunning := buf.isRunning
  let hasChips := !buf.attachments.isEmpty
  let chipRowH : SubPx := pxToSub 28
  let borderCol := if buf.dragHoverActive then pal.accent else pal.border
  let pillBg := if buf.dragHoverActive then pal.accentMuted else pal.elevatedSurface
  let buttonStyle : BoxStyle :=
    BoxStyle.row 0 |>.withAlign .center |>.withJustify .center
      |>.withFixedSize (pxToSub 24) (pxToSub 24)
  let withId (id : Option WidgetId) (node : WidgetNode) : WidgetNode :=
    match id with
    | some wid => WidgetNode.focusable wid node
    | none => node
  let attachIconCol := if attachActive then pal.accent else pal.textMuted
  let attachBtn : WidgetNode :=
    withId buf.attachButtonId <|
      WidgetNode.box
        (buttonStyle
          |>.withBg pal.plusBg
          |>.withRadius (pxToSub 12))
        [WidgetNode.box
          (BoxStyle.col 0 |>.withAlign .center |>.withFixedSize (pxToSub 10) (pxToSub 10))
          [ WidgetNode.rrect (BoxStyle.row 0 |>.withFixedSize (pxToSub 2) (pxToSub 4)) attachIconCol CornerRadii.zero
          , WidgetNode.rrect (BoxStyle.row 0 |>.withFixedSize (pxToSub 10) (pxToSub 2)) attachIconCol CornerRadii.zero
          , WidgetNode.rrect (BoxStyle.row 0 |>.withFixedSize (pxToSub 2) (pxToSub 4)) attachIconCol CornerRadii.zero ]]
        buf.attachButtonId
  let hasText := !buf.text.isEmpty || !buf.imePreeditText.isEmpty
  -- Two 24px buttons, two 8px gaps and the pill padding (which already holds the 1px border).
  -- The text inset is padding inside the text box, so it is not subtracted again: the text
  -- fills the pill and the send button stays on its right padding edge, as `.send` in the DOM
  -- (`OrbDesktop.Spec.ChromeGeometry`).
  let placeholderWidth := colW - pxToSub (48 + 16 + 22)
  let runs := buildComposerInlineRuns theme buf overrideRuns
  let lineH := pxToSub 18
  let editW := colW - pxToSub 26
  let inset := Edges.trbl 0 0 0 (pxToSub 2)
  let preeditCaretOff :=
    if buf.imePreeditText.isEmpty then 0
    else min buf.imePreeditText.length (buf.imeCursorScalar.getD buf.imePreeditText.length)
  let caretPos := ComposerBuffer.clampCursor buf.text buf.cursorOffset + preeditCaretOff
  let caretLen := buf.text.length + buf.imePreeditText.length
  let dispAnchor : Option Nat :=
    if !buf.imePreeditText.isEmpty then none
    else buf.selectionAnchor.map (ComposerBuffer.clampCursor buf.text)
  let selColor : Color := if theme.isDark then 0x3B82F64D else 0x2563EB38
  let caretSpec : Option TextCaretSpec :=
    some {
      owner := buf.composerWidgetId
      pos := caretPos
      length := caretLen
      color := pal.textPrimary
      anchor := dispAnchor
      selectionColor := selColor
    }
  -- Derive visible line count for standard pill mode directly from `wrapInlineRuns` (`1` line keeps
  -- exact `42px` golden height; multi-line & emergency-wrapped URLs expand up to `buf.maxPillLines`
  -- and scroll via `composerViewportId`, `Bug L3` & Wave 6 `D5` cure).
  let editorRuns := if hasText || tall then buildComposerEditorRuns runs else []
  let textInnerW : SubPx := placeholderWidth - inset.horizontal
  let rawLines : Nat :=
    if !hasText then 1
    else max 1 (wrapInlineRuns textInnerW lineH editorRuns).1.length
  let visiblePillLines : Nat := max 1 (min (max 1 buf.maxPillLines) rawLines)
  let pillTextH : SubPx := visiblePillLines * lineH
  let pillOuterH : SubPx := pxToSub 42 + (visiblePillLines - 1) * lineH
  let textNode : WidgetNode := if tall then
    let style := { BoxStyle.col 0 with
      minWidth := editW, maxWidth := editW
      minHeight := pxToSub 48, maxHeight := pxToSub 180 }
    let caret := if buf.wheelTop.isSome then none else some (caretPos, caretLen)
    let childStyle := { BoxStyle.row 0 with
      minWidth := editW, maxWidth := editW, padding := Edges.trbl 0 (pxToSub 12) 0 (pxToSub 2) }
    WidgetNode.scrollClip style { revealCaret := caret, offsetY := buf.wheelTop.getD 0 }
      (WidgetNode.text childStyle lineH editorRuns none caretSpec) (some composerViewportId) (hitTestable := false)
  else if hasText then
    let caret := if buf.wheelTop.isSome then none else some (caretPos, caretLen)
    let clipStyle := { BoxStyle.col 0 with
      grow := 1, maxWidth := placeholderWidth, minHeight := pillTextH, maxHeight := pillTextH }
    let childStyle := { BoxStyle.row 0 with maxWidth := placeholderWidth, padding := inset }
    WidgetNode.scrollClip clipStyle
      { revealCaret := caret, offsetY := buf.wheelTop.getD 0, showScrollbar := rawLines > visiblePillLines }
      (WidgetNode.text childStyle lineH editorRuns none caretSpec) (some composerViewportId) (hitTestable := false)
  else
    WidgetNode.text
      { BoxStyle.row 0 with
        grow := 1, clip := true
        maxWidth := placeholderWidth
        minHeight := lineH, maxHeight := lineH, padding := inset }
      lineH runs none caretSpec
  let sendBgCol := if hasText || isRunning then pal.sendBg else ((pal.sendBg &&& 0xFFFFFF00) ||| 0x47)
  let glyph : WidgetNode := if isRunning then
      WidgetNode.rrect (BoxStyle.row 0 |>.withFixedSize (pxToSub 6) (pxToSub 6)) pal.sendFg
        (CornerRadii.uniform (pxToSub 1))
    else
      .mk none false false (BoxStyle.row 0 |>.withFixedSize (pxToSub 14) (pxToSub 14))
        (.vectorIcon [[(80,130),(80,30)], [(35,75),(80,30),(125,75)]] pal.sendFg) []
  let sendBtn : WidgetNode :=
    withId buf.sendButtonId <|
      WidgetNode.box
        (buttonStyle
          |>.withBg sendBgCol
          |>.withRadius (if isRunning then theme.radiusMd else pxToSub 12))
        [glyph] buf.sendButtonId
  -- The native three-box blur at 16 px matches the falloff of the browser's
  -- `.dock .composer` 18 px CSS shadow; retain its 4 px offset and 8% opacity.
  -- Quiet focus: 1px `--focus-border` (`quietFocusChrome.borderWidth`), 0 outer halo.
  let quietBorderW : SubPx := pxToSub LeanUI.V2.quietFocusChrome.borderWidth
  let focusedPillBorderW := if focused then quietBorderW else theme.borderWidth
  let pill : WidgetNode :=
    WidgetNode.focusable buf.composerWidgetId <|
      WidgetNode.box
        (BoxStyle.row (pxToSub 8)
          |>.withAlign (if visiblePillLines > 1 then .«end» else .center)
          |>.withPadding (Edges.trbl (pxToSub 9) (pxToSub 10) (pxToSub 9) (pxToSub 12))
          |>.withFixedSize colW pillOuterH
          |>.withBg pillBg
          |>.withRadius (pxToSub 21)
          |>.withBorder focusedPillBorderW borderCol
          |>.withShadow { offsetY := pxToSub 4, blur := pxToSub 16, color := 0x00000014 })
        [attachBtn, textNode, sendBtn]
  let metaStyle : TextStyle :=
    { (Theme.mutedText theme) with sizeSub := pxToSub 12, lineHeightSub := pxToSub 18, color := pal.textMuted }
  let metaText (text : String) (width : SubPx) (clip : Bool := false) : WidgetNode :=
    let base := BoxStyle.row 0 |>.withFixedSize width (pxToSub 18)
    let st := if clip then { base with maxWidth := width, clip := true } else base
    WidgetNode.text st (pxToSub 18) [composerSynthRun metaStyle text]
  let selector (id : WidgetId) (text : String) (width : Nat) (clip : Bool := false) : WidgetNode :=
    WidgetNode.focusable id <|
      WidgetNode.box (BoxStyle.row (pxToSub 4) |>.withAlign .center
        |>.withFixedSize (pxToSub (width + 14)) (pxToSub 18))
        [metaText text (pxToSub width) clip, .mk none false false (BoxStyle.row 0 |>.withFixedSize (pxToSub 10) (pxToSub 10))
          (.vectorIcon WidgetNode.downChevronPaths pal.textMuted) []]
  let sep := metaText "·" (pxToSub 3)
  let (lblMachine, lblBackend, lblModel, lblEffort, lblPerm) :=
    underLabels.getD ("selected machine", "claudecode", "Default", "Default", "Supervised")
  let machineIconPaths : List (List (Int × Int)) :=
    [[(42,125),(25,121),(16,108),(17,92),(26,79),(43,73),(51,53),(68,44),(87,45),(104,56),(111,73),(126,74),(140,86),(143,103),(135,119),(122,125),(42,125)]]
  let ctxRingPaths : List (List (Int × Int)) :=
    [[(80,25),(110,33),(130,55),(135,80),(127,108),(106,128),(80,135),(52,127),(32,106),(25,80),(33,52),(54,32),(80,25)]]
  let underRow : WidgetNode :=
    WidgetNode.box
      (BoxStyle.row (pxToSub 6)
        |>.withAlign .center
        |>.withPadding (Edges.trbl 0 (pxToSub 12) (pxToSub 2) (pxToSub 12))
        |>.withFixedSize colW (pxToSub 36))
      [ .mk none false false (BoxStyle.row 0 |>.withFixedSize (pxToSub 12) (pxToSub 12))
          (.vectorIcon machineIconPaths pal.textMuted) []
      , selector 720 lblMachine 99 (lblMachine != "selected machine"), sep
      , selector 721 lblBackend 66 (lblBackend != "claudecode"), sep
      , WidgetNode.focusable 722 (metaText lblModel (pxToSub 40) (lblModel != "Default")), sep
      , selector 723 lblEffort 40 (lblEffort != "Default"), sep
      , selector 724 lblPerm 65 (lblPerm != "Supervised")
      , WidgetNode.box { BoxStyle.row 0 with grow := 1 } []
      , WidgetNode.box (BoxStyle.row (pxToSub 5) |>.withAlign .center |>.withFixedSize (pxToSub 34) (pxToSub 18))
          [ .mk none false false (BoxStyle.row 0 |>.withFixedSize (pxToSub 11) (pxToSub 11))
              (.vectorIcon ctxRingPaths pal.textMuted) []
          , metaText "3%" (pxToSub 18)
          ]
      ]
  let chipBar : List WidgetNode :=
    if hasChips then
      [WidgetNode.box
        (BoxStyle.row (pxToSub 6) |>.withAlign .center |>.withFixedSize colW chipRowH)
        (buf.attachments.map (buildAttachmentChipWidget theme))]
    else []
  if let some header := newAgentHeader then
    let toolbar := WidgetNode.box (BoxStyle.row (pxToSub 8) |>.withAlign .center |>.withFixedSize (colW - pxToSub 26) (pxToSub 24))
      ([attachBtn] ++ controls.toList ++ voice.toList ++ [sendBtn])
    let cardBorderW := if focused then quietBorderW else theme.borderWidth
    let cardStyle : BoxStyle :=
      (BoxStyle.col (pxToSub 6) |>.withPadding (Edges.trbl (pxToSub 10) (pxToSub 12) (pxToSub 10) (pxToSub 12))
        |>.withBg pillBg |>.withRadius (pxToSub 12) |>.withBorder cardBorderW borderCol)
    let card := WidgetNode.focusable buf.composerWidgetId <| WidgetNode.box
      { cardStyle with minWidth := colW, maxWidth := colW } (chipBar ++ [textNode, toolbar])
    WidgetNode.box (BoxStyle.col (pxToSub 10) |>.withAlign .center) [header, card]
  else
    WidgetNode.box
      (BoxStyle.col 0
        |>.withAlign .center
        |>.withPadding (Edges.trbl (pxToSub 10) (pxToSub 34) 0 (pxToSub 34))
        |>.withFixedSize availW composerH)
      (chipBar ++ [pill, controls.getD underRow])

end LeanUI.Widgets
