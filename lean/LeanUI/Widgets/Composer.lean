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

/-- Check in one zero-allocation UTF-8 `String.Pos.Raw` scan whether `s` contains any `\r`, `\t`,
C0 control (`< 0x20` except `\n`), or `DEL` (`0x7F`) requiring clipboard/input normalization (`W8-4`). -/
def hasUnnormalizedInputAux (s : String) (endBytes : Nat) (pos : String.Pos.Raw) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if pos.byteIdx < endBytes then
      let c := pos.get s
      let n := c.toNat
      if (n < 0x20 && c != '\n') || n == 0x7F then true
      else hasUnnormalizedInputAux s endBytes (pos.next s) fuel
    else false

/-- Structural character-list normalizer (`\r\n -> \n`, standalone `\r -> \n`, `\t -> 4 spaces`,
and strip non-`\n` C0 / `0x7F` DEL controls) via direct `List.rec` structural recursion. -/
def normalizeComposerChars : List Char → List Char
  | [] => []
  | c :: rest =>
    let tailNorm := normalizeComposerChars rest
    if c == '\r' then
      match rest with
      | [] => ['\n']
      | d :: _ => if d == '\n' then tailNorm else '\n' :: tailNorm
    else if c == '\t' then
      ' ' :: ' ' :: ' ' :: ' ' :: tailNorm
    else
      let n := c.toNat
      if (n < 0x20 && c != '\n') || n == 0x7F then tailNorm
      else c :: tailNorm

/-- Normalize pasted / committed / preedit `ComposerBuffer` text (`W8-4` & `W8-4a` cure):
returns `s` unchanged with `0` heap allocation when `s` is already clean (`\n` + printable UTF-8),
otherwise maps `\r\n -> \n`, standalone `\r -> \n`, `\t -> "    "`, and strips non-`\n` C0 / `0x7F`. -/
def normalizeComposerInput (s : String) : String :=
  let endBytes := s.utf8ByteSize
  if !hasUnnormalizedInputAux s endBytes ⟨0⟩ endBytes then s
  else String.ofList (normalizeComposerChars s.toList)

/-- Replace the range around the caret as one undoable edit (`0` `List Char` allocations via `utf8SpliceScalars`),
    normalizing `inserted` via `normalizeComposerInput` so every insertion path stays CRLF/C0-clean (`W8-4a`). -/
private def replaceAroundCursor (buf : ComposerBuffer) (delBefore delAfter : Nat)
    (inserted : String) : ComposerBuffer :=
  let norm := normalizeComposerInput inserted
  let cur := clampCursor buf.text buf.cursorOffset
  let (lo, hi) := buf.selectionRange?.getD (cur, cur)
  let start := lo - delBefore
  let stop := min buf.text.length (hi + delAfter)
  if norm.isEmpty && start == stop then buf
  else
    let nextCursor := start + norm.length
    { buf.pushUndoSnapshot with
      selectionAnchor := none
      imeCursorScalar := none
      text := utf8SpliceScalars buf.text start stop norm
      wheelTop := none
      preferredX := none
      cursorOffset := nextCursor
      imePreeditOffset := nextCursor
      imePreeditLen := 0
      imePreeditText := "" }

/-- Insert committed UTF-8 text at the caret or replacing the active selection
    (normalized via `normalizeComposerInput`, no-op when normalized input is empty, `W8-4a`). -/
def insertText (buf : ComposerBuffer) (inserted : String) : ComposerBuffer :=
  if (normalizeComposerInput inserted).isEmpty then buf else buf.replaceAroundCursor 0 0 inserted

/-- Delete Unicode scalars on either side of the caret. -/
def deleteAroundCursor (buf : ComposerBuffer) (delBefore delAfter : Nat) : ComposerBuffer :=
  buf.replaceAroundCursor delBefore delAfter ""

/-- Set or clear the active IME preedit composition string at `cursorOffset`
    (normalized via `normalizeComposerInput` so raw `\r`/C0 preedit never desyncs display lines, `W8-4a`). -/
def setPreedit (buf : ComposerBuffer) (preedit : String) : ComposerBuffer :=
  let norm := normalizeComposerInput preedit
  let cur := clampCursor buf.text buf.cursorOffset
  if norm.isEmpty && buf.imePreeditText.isEmpty && buf.imeCursorScalar.isNone then buf
  else if buf.imePreeditText == norm && buf.imePreeditOffset == cur && buf.imeCursorScalar.isNone then buf else
  { buf with
    wheelTop := none
    preferredX := none
    imeCursorScalar := none
    imePreeditOffset := cur
    imePreeditLen := norm.length
    imePreeditText := norm }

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
    -- Wayland counts bytes outside the selection in either direction.
    let (lo, hi) := buf.selectionRange?.getD (cur, cur)
    buf.replaceAroundCursor (coveredChars delBefore (chars.take lo).reverse)
      (coveredChars delAfter (chars.drop hi)) commitStr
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
      imeCursorScalar := none
      wheelTop := none
      preferredX := none
      text := prev.text
      cursorOffset := clampCursor prev.text prev.cursorOffset
      imePreeditOffset := clampCursor prev.text prev.cursorOffset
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
      imeCursorScalar := none
      wheelTop := none
      preferredX := none
      text := next.text
      cursorOffset := clampCursor next.text next.cursorOffset
      imePreeditOffset := clampCursor next.text next.cursorOffset
      undoStack := nextUndo
      redoStack := restRedo
      imePreeditLen := 0
      imePreeditText := "" }

/-- Insert text, normalizing `\r\n` / `\r` / `\t` / C0-DEL controls (`normalizeComposerInput`) and
replacing the active selection as one undoable edit if a selection is active (`W8-4`). -/
def insertTextReplacingSelection (buf : ComposerBuffer) (inserted : String) : ComposerBuffer :=
  let norm := normalizeComposerInput inserted
  match buf.selectionRange? with
  | none =>
    if norm.isEmpty then buf.clearSelection
    else
      let cur := clampCursor buf.text buf.cursorOffset
      let nextCur := cur + norm.length
      { buf.pushUndoSnapshot with
        text := utf8SpliceScalars buf.text cur cur norm
        selectionAnchor := none
        imeCursorScalar := none
        wheelTop := none
        preferredX := none
        cursorOffset := nextCur
        imePreeditOffset := nextCur
        imePreeditLen := 0
        imePreeditText := "" }
  | some (lo, hi) =>
    let nextCur := lo + norm.length
    { buf.pushUndoSnapshot with
      text := utf8SpliceScalars buf.text lo hi norm
      selectionAnchor := none
      imeCursorScalar := none
      wheelTop := none
      preferredX := none
      cursorOffset := nextCur
      imePreeditOffset := nextCur
      imePreeditLen := 0
      imePreeditText := "" }

/-- Deletion over an active selection consumes only that range. -/
def deleteSelectionOrAround (buf : ComposerBuffer) (delBefore delAfter : Nat) : ComposerBuffer :=
  match buf.selectionRange? with
  | some (lo, hi) =>
    { buf.pushUndoSnapshot with
      text := utf8SpliceScalars buf.text lo hi ""
      selectionAnchor := none
      imeCursorScalar := none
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

/-- Adjust manual `wheelTop` (when active) just enough to keep the caret row `[row.top, row.top + row.height]`
    visible inside `vpH` (`viewportHSub`, defaulting to `max 1 maxPillLines * pxToSub 18`, `W7-2` cure). -/
def revealRowInWheelTop (wheelTop : Option SubPx) (maxPillLines : Nat)
    (rows : List EditorRow) (pos : Nat) (viewportHSub : Option SubPx := none) : Option SubPx :=
  match wheelTop with
  | none => none
  | some top =>
    match rows[editorRowIndex rows pos]? with
    | none => some top
    | some row =>
      let vpH : SubPx := max 1 (viewportHSub.getD (max 1 maxPillLines * pxToSub 18))
      if row.top < top then some row.top
      else if row.top + row.height > top + vpH then some (min row.top ((row.top + row.height) - vpH))
      else some top

/-- Place or extend (`shiftHeld = true`) the caret/selection at content-relative `(relXSub, relYSub)`
    against laid-out `EditorRow`s (`Bug L6` cure). -/
def clickAt (buf : ComposerBuffer) (rows : List EditorRow)
    (relXSub relYSub : Int) (shiftHeld : Bool := false)
    (viewportHSub : Option SubPx := none) : ComposerBuffer :=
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
      wheelTop := revealRowInWheelTop buf.wheelTop buf.maxPillLines rows rawPos viewportHSub
      preferredX := none }

/-- Extend pointer drag selection from the press anchor to `(relXSub, relYSub)`, auto-scrolling
    any manual `wheelTop` so offscreen dragged selection endpoints become visible (`W7-2` cure). -/
def dragTo (buf : ComposerBuffer) (rows : List EditorRow) (relXSub relYSub : Int)
    (viewportHSub : Option SubPx := none) : ComposerBuffer :=
  if buf.text.isEmpty then buf
  else
    let cur := clampCursor buf.text buf.cursorOffset
    let anc := buf.selectionAnchor.map (clampCursor buf.text) |>.getD cur
    let rawPos := hitTestEditorRows rows relXSub relYSub
    let pos := buf.displayToCommittedScalar rawPos
    { buf with
      cursorOffset := pos
      imePreeditOffset := pos
      selectionAnchor := some anc
      wheelTop := revealRowInWheelTop buf.wheelTop buf.maxPillLines rows rawPos viewportHSub
      preferredX := none }

/-- Classify a UAX #29 grapheme cluster by its initial base scalar `chars[g]` (`0` = line break/OOB,
    `1` = word, `2` = horizontal whitespace, `3` = punctuation/symbol). -/
@[inline] def graphemeSpanClass (chars : Array Char) (g : Nat) : Nat :=
  if h : g < chars.size then
    let c := chars[g]
    if c == '\n' || c == '\r' then 0
    else if LeanUI.isWordChar c then 1
    else if LeanUI.isHorizSpace c then 2
    else 3
  else 0

def stepGraphemeSpanBackAux (chars : Array Char) (cls cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
    if cur == 0 then 0
    else
      let p := prevGraphemePos chars cur
      if p < cur && graphemeSpanClass chars p == cls then
        stepGraphemeSpanBackAux chars cls p fuel
      else cur

def stepGraphemeSpanFwdAux (chars : Array Char) (cls cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
    if cur ≥ chars.size then chars.size
    else if graphemeSpanClass chars cur == cls then
      let nxt := nextGraphemePos chars cur
      if nxt > cur then stepGraphemeSpanFwdAux chars cls nxt fuel else cur
    else cur

/-- Compute UAX #29 grapheme-aligned `(selectionAnchor?, cursorOffset)` for a double-click at `rawHit`:
    collapses cleanly on empty trailing rows after `'\n'` or on `'\n'` itself (`W7-1` cure), and
    never splits multi-scalar grapheme clusters (`"-\u0301a"`, `"cafe\u0301"`, `"👨‍👩‍👧‍👦"`). -/
def doubleClickSpan (chars : Array Char) (rawHit : Nat) : Option Nat × Nat :=
  let n := chars.size
  if n == 0 then (none, 0)
  else
    let clamped := min n rawHit
    if clamped == n then
      if chars[n - 1]! == '\n' || chars[n - 1]! == '\r' then (none, n)
      else
        let g := prevGraphemePos chars n
        let cls := graphemeSpanClass chars g
        if cls == 0 then (none, n)
        else
          let lo := stepGraphemeSpanBackAux chars cls g g
          let hi := stepGraphemeSpanFwdAux chars cls g (n - g)
          (if lo == hi then none else some lo, hi)
    else
      let g := snapToGraphemeStart chars clamped
      let cls := graphemeSpanClass chars g
      if cls == 0 then (none, g)
      else
        let lo := stepGraphemeSpanBackAux chars cls g g
        let hi := stepGraphemeSpanFwdAux chars cls g (n - g)
        (if lo == hi then none else some lo, hi)

/-- Select the UAX #29 grapheme-aligned word (or contiguous whitespace/punctuation span) under `(relXSub, relYSub)`,
    picking the glyph box under the pointer rather than the nearest insertion stop. -/
def doubleClickAt (buf : ComposerBuffer) (rows : List EditorRow) (relXSub relYSub : Int) :
    ComposerBuffer :=
  if buf.text.isEmpty then buf
  else
    match editorRowAtY? rows relYSub with
    | none => buf
    | some row =>
      let xNat := (max 0 relXSub).toNat
      let rowEndX := max row.endX row.widthSub
      let glyph := row.stops.foldl (fun pos p => if p.2 ≤ xNat && p.2 < rowEndX then p.1 else pos) row.start
      let chars := buf.text.toList.toArray
      let rawHit := buf.displayToCommittedScalar glyph
      let (anc?, hi) := doubleClickSpan chars rawHit
      { buf with
        selectionAnchor := anc?
        cursorOffset := hi
        imePreeditOffset := hi
        preferredX := none }

/-- Select the logical line (`'\n'`-delimited) under `(relXSub, relYSub)` on triple-click,
revealing the target row inside any active manual `wheelTop` (`W8-4`). -/
def tripleClickAt (buf : ComposerBuffer) (rows : List EditorRow) (relXSub relYSub : Int)
    (viewportHSub : Option SubPx := none) : ComposerBuffer := Id.run do
  if buf.text.isEmpty then return buf
  let chars := buf.text.toList.toArray
  let n := chars.size
  let rawDisp := hitTestEditorRows rows relXSub relYSub
  let hit := min n (buf.displayToCommittedScalar rawDisp)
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
    wheelTop := revealRowInWheelTop buf.wheelTop buf.maxPillLines rows rawDisp viewportHSub
    preferredX := none }

/-- Scan backward in UTF-8 bytes across at most `nlRem` `'\n'` line breaks, returning `(pStart, backScalars)`
    where `pStart` lies either at `⟨0⟩` or immediately after `'\n'` (an exact UAX #29 GB4 boundary). -/
def scanBackNewlinesAux (s : String) (pos : String.Pos.Raw) (nlRem backScalars : Nat) :
    Nat → String.Pos.Raw × Nat
  | 0 => (pos, backScalars)
  | fuel + 1 =>
    if pos.byteIdx == 0 || nlRem == 0 then (pos, backScalars)
    else
      let prev := pos.prev s
      if prev.get s == '\n' then
        if nlRem == 1 then (pos, backScalars)
        else scanBackNewlinesAux s prev (nlRem - 1) (backScalars + 1) fuel
      else
        scanBackNewlinesAux s prev nlRem (backScalars + 1) fuel

/-- Scan forward in UTF-8 bytes across at most `nlRem` `'\n'` line breaks (including the terminating
    `'\n'` so `CR × LF` GB3 pairs stay intact), avoiding full-buffer `List Char` allocation (`W7-5`). -/
def scanFwdNewlinesAux (s : String) (endBytes : Nat) (pos : String.Pos.Raw) (nlRem : Nat) :
    Nat → String.Pos.Raw
  | 0 => pos
  | fuel + 1 =>
    if pos.byteIdx ≥ endBytes || nlRem == 0 then pos
    else
      let c := pos.get s
      let nxt := pos.next s
      if c == '\n' then
        scanFwdNewlinesAux s endBytes nxt (nlRem - 1) fuel
      else
        scanFwdNewlinesAux s endBytes nxt nlRem fuel

/-- Extract a local 2-newline-bounded `(winArr, winStartScalar, localCur)` UTF-8 window around `cur`.
    Because `'\n'` is an unconditional UAX #29 GB4/GB5 & word-motion boundary, grapheme/word/Home/End
    queries at `localCur` inside `winArr` match full-buffer `buf.text.toList.toArray` identically. -/
def localCursorWindow (s : String) (cur : Nat) : Array Char × Nat × Nat :=
  let endBytes := s.utf8ByteSize
  let pCur := bytePosOfScalar s cur
  let (pStart, backScalars) := scanBackNewlinesAux s pCur 2 0 pCur.byteIdx
  let pEnd := scanFwdNewlinesAux s endBytes pCur 2 (endBytes - pCur.byteIdx)
  let winStr := String.Pos.Raw.extract s pStart pEnd
  (winStr.toList.toArray, cur - backScalars, backScalars)

def scanLineStartLocalAux (arr : Array Char) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if arr[k]! == '\n' then k + 1 else scanLineStartLocalAux arr k

def scanLineEndLocalAux (arr : Array Char) (idx : Nat) : Nat → Nat
  | 0 => idx
  | fuel + 1 =>
    if idx ≥ arr.size || arr[idx]! == '\n' then idx
    else scanLineEndLocalAux arr (idx + 1) fuel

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
  let withMoved (pos : Nat) (keepGoal : Option SubPx := none)
      (nextWheel : Option SubPx := none) : ComposerBuffer :=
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
      wheelTop := nextWheel }
  if ctrlHeld && !altHeld && !logoHeld && (key == 0xff50 || key == 0xff57) then
    return some (withMoved (if key == 0xff50 then 0 else len))
  if plainNav && (key == 0xff52 || key == 0xff54) && !rows.isEmpty then
    if len == 0 then return some (buf.clearSelection)
    let i := editorRowIndex rows cur
    let row := rows[i]!
    let closest (points : List (Nat × Nat)) (goal : Nat) :=
      let distance (x : Nat) := max x goal - min x goal
      points.foldl (fun best p => if distance p.1 < distance best.1 then p else best)
        (points.headD (0, 0))
    let goal := buf.preferredX.getD (closest row.stops cur).2
    let j := if key == 0xff52 then i - 1 else min (i + 1) (rows.length - 1)
    let rawPos := if i == j then (if key == 0xff52 then 0 else len) else
      (closest (rows[j]!.stops.map Prod.swap) goal).2
    let commPos := buf.displayToCommittedScalar rawPos
    let (uArr, uBase, uLoc) := localCursorWindow buf.text commPos
    let snappedPos := min len (uBase + snapToGraphemeStart uArr uLoc)
    let keepGoal := if i == j then none else some goal
    let nextWheel := revealRowInWheelTop buf.wheelTop buf.maxPillLines rows rawPos
    return some (withMoved snappedPos keepGoal nextWheel)
  if plainNav && !shiftHeld then
    if let some (lo, hi) := buf.selectionRange? then
      if key == 0xff51 then return some (withMoved lo)
      if key == 0xff53 then return some (withMoved hi)
  let isCtrlW := ctrlHeld && !altHeld && !logoHeld && !shiftHeld && lower == 0x77
  let isLineKillBack :=
    (primaryHeld && !shiftHeld && lower == 0x75) ||
    (logoHeld && !ctrlHeld && !altHeld && !shiftHeld && key == 0xff08)
  let isLogoLineNav := logoHeld && !ctrlHeld && !altHeld && (key == 0xff51 || key == 0xff53)
  let needsWindow :=
    isCtrlW || isLineKillBack || isLogoLineNav || key == 0xff08 || key == 0xffff ||
    (wordMod && (key == 0xff51 || key == 0xff53)) ||
    (plainNav && (key == 0xff51 || key == 0xff53 || key == 0xff50 || key == 0xff57))
  if !needsWindow then return none
  let (winArr, winBase, localCur) := localCursorWindow buf.text cur
  -- `Ctrl/Super+U` or `Super+Backspace` deletes from caret back to logical line start (`W8-4`).
  if isLineKillBack then
    if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
    if cur == 0 then return some buf
    let lineStart := winBase + snapToGraphemeEnd winArr (scanLineStartLocalAux winArr localCur)
    if cur ≤ lineStart then return some buf
    let endCur := winBase + snapToGraphemeEnd winArr localCur
    return some (buf.deleteSelectionOrAround (cur - lineStart) (endCur - cur))
  -- `Super+Left` / `Super+Right` (`m2air` logical line Home/End, with `Shift` selection support).
  if isLogoLineNav then
    let pos :=
      if key == 0xff51 then
        winBase + snapToGraphemeEnd winArr (scanLineStartLocalAux winArr localCur)
      else
        let searchFrom := snapToGraphemeStart winArr localCur
        let rawEnd := scanLineEndLocalAux winArr searchFrom (winArr.size - searchFrom)
        winBase + snapToGraphemeStart winArr rawEnd
    return some (withMoved pos)
  -- Readline / GTK `Ctrl+W` deletes previous grapheme-aligned word (or active selection).
  if isCtrlW then
    if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
    if cur == 0 then return some buf
    let prev := winBase + prevWordGraphemePos winArr localCur
    let endCur := winBase + snapToGraphemeEnd winArr localCur
    return some (buf.deleteSelectionOrAround (cur - prev) (endCur - cur))
  if key == 0xff08 then
    if wordMod && !shiftHeld then
      if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
      if cur == 0 then return some buf
      let prev := winBase + prevWordGraphemePos winArr localCur
      let endCur := winBase + snapToGraphemeEnd winArr localCur
      return some (buf.deleteSelectionOrAround (cur - prev) (endCur - cur))
    if plainNav then
      if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
      if cur == 0 then return some buf
      let prev := winBase + prevGraphemePos winArr localCur
      let endCur := winBase + snapToGraphemeEnd winArr localCur
      return some (buf.deleteSelectionOrAround (cur - prev) (endCur - cur))
    return none
  if key == 0xffff then
    if wordMod && !shiftHeld then
      if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
      if cur == len then return some buf
      let startCur := winBase + snapToGraphemeStart winArr localCur
      let nxt := winBase + nextWordGraphemePos winArr localCur
      return some (buf.deleteSelectionOrAround (cur - startCur) (nxt - cur))
    if plainNav then
      if buf.hasSelection then return some (buf.deleteSelectionOrAround 0 0)
      if cur == len then return some buf
      let startCur := winBase + snapToGraphemeStart winArr localCur
      let nxt := winBase + nextGraphemePos winArr localCur
      return some (buf.deleteSelectionOrAround (cur - startCur) (nxt - cur))
    return none
  if wordMod && (key == 0xff51 || key == 0xff53) then
    let pos :=
      if key == 0xff51 then winBase + prevWordGraphemePos winArr localCur
      else winBase + nextWordGraphemePos winArr localCur
    return some (withMoved pos)
  if !plainNav then return none
  let pos ← match key with
    | 0xff51 => pure (winBase + prevGraphemePos winArr localCur)
    | 0xff53 => pure (winBase + nextGraphemePos winArr localCur)
    | 0xff50 =>
      let lineStart := scanLineStartLocalAux winArr localCur
      pure (winBase + snapToGraphemeEnd winArr lineStart)
    | 0xff57 =>
      let searchFrom := snapToGraphemeStart winArr localCur
      let rawEnd := scanLineEndLocalAux winArr searchFrom (winArr.size - searchFrom)
      pure (winBase + snapToGraphemeStart winArr rawEnd)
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

/-- Display-space caret: committed cursor plus the interior preedit scalar (`none` = end of preedit). -/
def editorCaretPos (buf : ComposerBuffer) : Nat :=
  let len := buf.imePreeditText.length
  clampCursor buf.text buf.cursorOffset + min len (buf.imeCursorScalar.getD len)

/-- Unicode scalars fully covered by a leading UTF-8 byte budget. -/
private def preeditScalarOffset : List Char → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | c :: cs, n =>
    let sz := c.utf8Size
    if n < sz then 0 else preeditScalarOffset cs (n - sz) + 1

/-- Map a Wayland preedit cursor byte range to a scalar offset.
    `(none, true)` hides the caret when both ends are negative on a non-empty string. -/
def preeditCursorFromUtf8Bytes (text : String) (cb ce : Int) : Option Nat × Bool :=
  if text.isEmpty then (none, false)
  else if cb < 0 && ce < 0 then (none, true)
  else
    let bytes := (if cb < 0 then ce else cb).toNat
    (some (preeditScalarOffset text.toList bytes), false)

/-- Apply one composition event, mapping raw Wayland UTF-8 `cb`/`ce` bytes through `normalizeComposerInput`
and replacing any active selection on `.imeBatch`. The `Bool` is `true` iff the preedit caret is hidden. -/
def editCompositionEvent (buf : ComposerBuffer) (ev : Event) : ComposerBuffer × Bool :=
  match ev with
  | .preedit text cb ce =>
    let (norm, caret) := ImeCaret.fromRawPreedit normalizeComposerInput text cb ce
    ({ (buf.setPreedit norm) with imeCursorScalar := caret.scalar }, caret.hidden)
  | .imeBatch db da commit text cb ce =>
    let (norm, caret) := ImeCaret.fromRawPreedit normalizeComposerInput text cb ce
    ({ (buf.applyImeBatchReplacingSelection db da commit norm) with imeCursorScalar := caret.scalar }, caret.hidden)
  | .text text =>
    if (normalizeComposerInput text).isEmpty then (buf, false)
    else ({ (buf.insertTextReplacingSelection text) with imeCursorScalar := none }, false)
  | .composerReturn true =>
    ({ buf.insertNewline with imeCursorScalar := none }, false)
  | _ => (buf, false)

/-- Drop the active preedit and any interior composition caret. -/
def cancelComposition (buf : ComposerBuffer) : ComposerBuffer :=
  { buf.setPreedit "" with imeCursorScalar := none }

end ComposerBuffer

def composerSynthGlyphsAux (arr : Array Char) (charAdv : SubPx) (idx lastBase : Nat) :
    List Char → List ShapedGlyph
  | [] => []
  | c :: cs =>
    let isBase := isGraphemeBoundaryAt arr idx
    let base := if isBase then idx else lastBase
    let g : ShapedGlyph :=
      { glyphId := c.toNat
        cluster := base
        xAdvance := if isBase then charAdv else 0
        isBreakOpportunity := c == ' '
        isHardBreak := c == '\n' }
    g :: composerSynthGlyphsAux arr charAdv (idx + 1) base cs

/-- Tail-recursive pure-ASCII `[0x20..0x7E]` glyph list builder (`0` substring extract, `0` `List Char` /
    `Array Char` allocation, `0` `isGraphemeBoundaryAt` calls, `W7-5` optimization). -/
def composerAsciiWordGlyphsAux (s : String) (bStart : Nat) (charAdv : SubPx)
    (acc : List ShapedGlyph) : Nat → List ShapedGlyph
  | 0 => acc
  | k + 1 =>
    let c := ( ⟨bStart + k⟩ : String.Pos.Raw ).get s
    let g : ShapedGlyph :=
      { glyphId := c.toNat
        cluster := k
        xAdvance := charAdv
        isBreakOpportunity := c == ' '
        isHardBreak := c == '\n' }
    composerAsciiWordGlyphsAux s bStart charAdv (g :: acc) k

/-- Deterministic fallback `InlineRun` synthesizer for composer text, IME preedit, and chips.
    Groups extended grapheme clusters (`isGraphemeBoundaryAt`) under their base scalar `cluster`
    while keeping one `ShapedGlyph` per `Char` so `shapeKitWidgetTree` reconstructs `txt` intact. -/
@[inline] def composerSynthRun (style : TextStyle) (text : String) : InlineRun :=
  let charAdv : SubPx := max (6 * subPerPx) (style.sizeSub / 2)
  let cs := text.toList
  let arr := cs.toArray
  let glyphs := composerSynthGlyphsAux arr charAdv 0 0 cs
  { scalarLen := some arr.size, glyphs := glyphs, style := style,
    allowBreakAfter := true, hardBreakAfter := false, isSynthetic := true }

@[inline] def emitComposerWordRun (style : TextStyle) (charAdv : SubPx) (s : String)
    (bStart bEnd : Nat) (asciiPrintable : Bool) (hardBreak : Bool) : InlineRun :=
  if asciiPrintable then
    let len := bEnd - bStart
    { scalarLen := some len
      glyphs := composerAsciiWordGlyphsAux s bStart charAdv [] len
      style := style
      allowBreakAfter := true
      hardBreakAfter := hardBreak
      isSynthetic := true }
  else
    { (composerSynthRun style (String.Pos.Raw.extract s ⟨bStart⟩ ⟨bEnd⟩)) with
      hardBreakAfter := hardBreak }

def composerTextRunsUtf8Aux (style : TextStyle) (charAdv : SubPx) (s : String) (endBytes : Nat)
    (wordStart : Nat) (asciiPrintable : Bool) (pos : String.Pos.Raw) (acc : Array InlineRun) :
    Nat → List InlineRun
  | 0 =>
    if wordStart < endBytes then
      (acc.push (emitComposerWordRun style charAdv s wordStart endBytes asciiPrintable false)).toList
    else acc.toList
  | fuel + 1 =>
    if pos.byteIdx ≥ endBytes then
      if wordStart < endBytes then
        (acc.push (emitComposerWordRun style charAdv s wordStart endBytes asciiPrintable false)).toList
      else acc.toList
    else
      let ch := pos.get s
      let nxt := pos.next s
      if ch == '\n' then
        let r := emitComposerWordRun style charAdv s wordStart pos.byteIdx asciiPrintable true
        composerTextRunsUtf8Aux style charAdv s endBytes nxt.byteIdx true nxt (acc.push r) fuel
      else if ch == ' ' then
        let breaksAfterSpace : Bool :=
          if nxt.byteIdx ≥ endBytes then true
          else
            let nextCh := nxt.get s
            if nextCh.toNat < 0x80 then true
            else isGraphemeControl nextCh || (!isGraphemeExtend nextCh && !isZWJ nextCh)
        if breaksAfterSpace then
          let r := emitComposerWordRun style charAdv s wordStart nxt.byteIdx asciiPrintable false
          composerTextRunsUtf8Aux style charAdv s endBytes nxt.byteIdx true nxt (acc.push r) fuel
        else
          composerTextRunsUtf8Aux style charAdv s endBytes wordStart false nxt acc fuel
      else
        let n := ch.toNat
        let okAscii := asciiPrintable && 0x20 ≤ n && n ≤ 0x7E
        composerTextRunsUtf8Aux style charAdv s endBytes wordStart okAscii nxt acc fuel

/-- Keep explicit line breaks and word boundaries through native font shaping without splitting
    a space from any trailing combining marks (`" \u0301"`, `Quorum Q6-5`), scanning UTF-8 directly
    without materializing a full-buffer `Array Char` (`W7-5` optimization). -/
def composerTextRuns (style : TextStyle) (text : String) : List InlineRun :=
  let endBytes := text.utf8ByteSize
  if endBytes == 0 then []
  else
    let charAdv : SubPx := max (6 * subPerPx) (style.sizeSub / 2)
    composerTextRunsUtf8Aux style charAdv text endBytes 0 true ⟨0⟩ #[] endBytes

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
      let cur := ComposerBuffer.clampCursor buf.text buf.cursorOffset
      let pCur := ComposerBuffer.bytePosOfScalar buf.text cur
      let beforeStr := String.Pos.Raw.extract buf.text ⟨0⟩ pCur
      let afterStr := String.Pos.Raw.extract buf.text pCur ⟨buf.text.utf8ByteSize⟩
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
    (focused : Bool := false) (hideCaret : Bool := false) (scrollbarOpacity : Nat := 255) : WidgetNode :=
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
      hideBar := hideCaret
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
    WidgetNode.scrollClip style
      { revealCaret := caret, offsetY := buf.wheelTop.getD 0
        showScrollbar := scrollbarOpacity > 0, scrollbarOpacity := scrollbarOpacity }
      (WidgetNode.text childStyle lineH editorRuns none caretSpec) (some composerViewportId) (hitTestable := false)
  else if hasText then
    let caret := if buf.wheelTop.isSome then none else some (caretPos, caretLen)
    let clipStyle := { BoxStyle.col 0 with
      grow := 1, maxWidth := placeholderWidth, minHeight := pillTextH, maxHeight := pillTextH }
    let childStyle := { BoxStyle.row 0 with maxWidth := placeholderWidth, padding := inset }
    WidgetNode.scrollClip clipStyle
      { revealCaret := caret, offsetY := buf.wheelTop.getD 0
        showScrollbar := (rawLines > visiblePillLines) && scrollbarOpacity > 0
        scrollbarOpacity := scrollbarOpacity }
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

/-- How long a scroll delta keeps the composer scrollbar revealed. -/
def composerScrollbarRevealMs : Nat := 900
/-- Pointer distance from the right edge that counts as near the gutter. -/
def composerScrollbarNearRightPx : Nat := 48
/-- Pointer distance from the right edge that expands the gutter. -/
def composerScrollbarExpandZonePx : Nat := 22
/-- Compact thumb width. -/
def composerScrollbarCompactWidthPx : Nat := 5
/-- Expanded thumb width while dragging or inside the expand zone. -/
def composerScrollbarExpandedWidthPx : Nat := 8

/-- Auto-hiding expanding composer scrollbar (`Orb` `#2861` / `#2885`). -/
structure ComposerScrollbarState where
  visibleUntilMs : Nat := 0
  pointerNearRight : Bool := false
  gutterExpanded : Bool := false
  dragging : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace ComposerScrollbarState

/-- A non-zero vertical delta extends the reveal window; a zero delta is a no-op. -/
def onScrollDelta (st : ComposerScrollbarState) (dySub : Int) (nowMs : Nat) : ComposerScrollbarState :=
  if dySub != 0 then
    { st with visibleUntilMs := max st.visibleUntilMs (nowMs + composerScrollbarRevealMs) }
  else
    st

/-- Track whether the pointer is in the right-edge reveal or expand zone. Touch clears both. -/
def onPointerMove (st : ComposerScrollbarState) (boxWidthPx relXPx : Int) (isTouch : Bool := false) :
    ComposerScrollbarState :=
  if isTouch then
    { st with pointerNearRight := false, gutterExpanded := false }
  else
    { st with
      pointerNearRight :=
        boxWidthPx > 0 && relXPx ≥ 0 && relXPx ≥ boxWidthPx - Int.ofNat composerScrollbarNearRightPx &&
          relXPx ≤ boxWidthPx
      gutterExpanded :=
        boxWidthPx > 0 && relXPx ≥ 0 && relXPx ≥ boxWidthPx - Int.ofNat composerScrollbarExpandZonePx &&
          relXPx ≤ boxWidthPx }

/-- Pointer left the composer: drop proximity and expansion, keep drag and reveal timer. -/
def onPointerLeave (st : ComposerScrollbarState) : ComposerScrollbarState :=
  { st with pointerNearRight := false, gutterExpanded := false }

/-- Begin a thumb drag. -/
def onDragStart (st : ComposerScrollbarState) : ComposerScrollbarState :=
  { st with dragging := true }

/-- End a thumb drag. Touch also clears proximity and expansion. -/
def onDragEnd (st : ComposerScrollbarState) (isTouch : Bool := false) : ComposerScrollbarState :=
  if isTouch then
    { st with dragging := false, pointerNearRight := false, gutterExpanded := false }
  else
    { st with dragging := false }

/-- Window blur cancels drag, proximity, and expansion. -/
def onWindowBlur (st : ComposerScrollbarState) : ComposerScrollbarState :=
  { st with dragging := false, pointerNearRight := false, gutterExpanded := false }

/-- Overflow plus drag, right-edge hover, or an unexpired reveal window. -/
def isVisible (st : ComposerScrollbarState) (hasOverflow : Bool) (nowMs : Nat) : Bool :=
  hasOverflow && (st.dragging || st.pointerNearRight || nowMs < st.visibleUntilMs)

/-- Expanded width while dragging or inside the expand zone; otherwise compact. -/
def thumbWidthPx (st : ComposerScrollbarState) : Nat :=
  if st.dragging || st.gutterExpanded then composerScrollbarExpandedWidthPx
  else composerScrollbarCompactWidthPx

/-- Fully opaque while visible, otherwise hidden. -/
def opacity (st : ComposerScrollbarState) (hasOverflow : Bool) (nowMs : Nat) : Nat :=
  if st.isVisible hasOverflow nowMs then 255 else 0

end ComposerScrollbarState

end LeanUI.Widgets
