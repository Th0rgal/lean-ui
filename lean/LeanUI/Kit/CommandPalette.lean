import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Kit.Theme
import LeanUI.Kit.Icons
import LeanUI.Kit.SidebarTree
/-!
# LeanUI.Kit.CommandPalette — `560px` `Cmd+K` / `Cmd+Shift+F` Quick-Jump Palette with IME Preedit (`0` FFI)

Reusable native modal command & search palette shared across Orb, Scribe, Folio Photos, and Fuji Bridge:
- `560px` centered card over a subtle scrim (`0x00000048` Dark / `0x00000024` Light), frosted card
  surface (`0x1E1E1ED8` Dark / `0xF6F6F4E2` Light) with `1px` `pal.border` and `10px` radius.
- Live IME composition preedit underlined in `pal.accent`, full `Select-All` highlight, `Esc` keycap
  badge, `42px` result rows with leading vector icon, title, subtitle, and trailing shortcut pill,
  plus a `28px` keyboard hint & tabular match-count footer.
-/
namespace LeanUI.Kit.CommandPalette

open LeanUI
open LeanUI.Kit.Theme
open LeanUI.Kit.Icons

/-- Reserved hit-region ID for the modal card bounds (used to distinguish inside clicks from scrim dismiss). -/
def paletteCardHitId : Nat := 910000

/-- Base hit-region ID for visible palette result rows (`910100 + visibleIndex`). -/
def paletteRowHitBase : Nat := 910100

/-- One searchable/actionable command or item in the palette. -/
structure PaletteItem where
  id : String
  title : String
  subtitle : String := ""
  icon : String := "search"
  shortcut : String := ""
  iconColor : Option Color := none
  keywords : String := ""
  deriving Repr, BEq, Inhabited

/-- Default inner width (`SubPx`) of `queryBox` on viewports `≥ 608px` (`cardW = 560px`,
`innerW = 544px`, `queryW = 544 - 92 = 452px`, `W10-1`). -/
def defaultPaletteQueryWSub : SubPx := pxToSub 452

/-- Horizontal logical-pixel offset (`39px`) from the Command Palette card's left border to `queryBox`
(`14px` searchBar padding + `15px` search icon + `10px` row gap, `W10-1`). -/
def paletteQueryOriginInCardPx : Nat := 39

/-- Pure state of the Command Palette (`Cmd+K` / `Cmd+Shift+F`).
`cursor = none` represents the caret at the end of `query` (`query.length`), preserving full
backward source compatibility with literal `PaletteState` initializers (`W10-1`). -/
structure PaletteState where
  isOpen : Bool := false
  query : String := ""
  preedit : String := ""
  selectedIdx : Nat := 0
  scrollRemainder : Int := 0
  selectedAll : Bool := false
  placeholder : String := "Search notes, photos, or commands…"
  cursor : Option Nat := none
  imeCaret : ImeCaret := {}
  deriving Repr, BEq, Inhabited

namespace PaletteState

/-- Normalize pasted / IME single-line palette input by converting `\r\n`, `\r`, `\n`, and `\t` to
`' '` while stripping remaining C0 control bytes (`< 0x20`) and `DEL` (`0x7f`, `W10-1`). -/
def normalizePaletteChars : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == '\r' then
      match rest with
      | d :: _ =>
        if d == '\n' then normalizePaletteChars rest
        else ' ' :: normalizePaletteChars rest
      | [] => [' ']
    else if c == '\n' || c == '\t' then
      ' ' :: normalizePaletteChars rest
    else if c.toNat ≥ 0x20 && c.toNat != 0x7f then
      c :: normalizePaletteChars rest
    else
      normalizePaletteChars rest

/-- Number of complete leading Unicode scalars covered by a Wayland UTF-8 byte count (`W10-1`). -/
def coveredUtf8Scalars (bytes : Nat) : List Char → Nat
  | [] => 0
  | c :: rest =>
    let sz := c.utf8Size
    if bytes < sz then 0
    else if bytes == sz then 1
    else 1 + coveredUtf8Scalars (bytes - sz) rest

/-- Canonicalize `cur` against `len`: `none` when at/past `len` (caret at end), else `some cur` (`W10-1`). -/
@[inline] def canonicalCursor (len cur : Nat) : Option Nat :=
  if cur ≥ len then none else some cur

/-- Effective UAX #29 grapheme-aligned scalar caret position in `[0, st.query.length]` (`W10-1`). -/
def effectiveCursor (st : PaletteState) : Nat :=
  let arr := st.query.toList.toArray
  snapToGraphemeStart arr (min arr.size (st.cursor.getD arr.size))

/-- Substring / token filter ranking exact prefix matches ahead of general substring matches. -/
def filterItems (st : PaletteState) (catalog : Array PaletteItem) : Array PaletteItem :=
  let q := st.query.trimAscii.toString.toLower
  if q.isEmpty then catalog
  else
    let tokens := (q.splitOn " ").filter (!·.isEmpty)
    let matchesAll (it : PaletteItem) : Bool :=
      let hay := (it.title ++ " " ++ it.subtitle ++ " " ++ it.keywords).toLower
      tokens.all fun tok => (hay.splitOn tok).length > 1
    let matched := catalog.filter matchesAll
    let (prefixes, rest) := matched.partition fun it => it.title.toLower.startsWith q
    prefixes ++ rest

def openFresh (st : PaletteState) (placeholder : Option String := none) : PaletteState :=
  { st with
    isOpen := true
    query := ""
    preedit := ""
    scrollRemainder := 0, selectedIdx := 0
    selectedAll := false
    placeholder := placeholder.getD st.placeholder
    cursor := none
    imeCaret := {} }

def close (st : PaletteState) : PaletteState :=
  { st with
    isOpen := false
    preedit := ""
    selectedAll := false
    cursor := none
    imeCaret := {} }

/-- Cap `clean` scalars to fit within `cap - existingLen` remaining capacity while snapping
truncation to a UAX #29 grapheme boundary whenever one exists above `0` (falling back to `rem` on a
single >`rem`-scalar zalgo cluster so pastes never collapse to `""`, and returning `[]` when
`existingLen ≥ cap` so pre-existing committed scalars are never deleted; `W10-1` Quorum `F1`/`F2` cure). -/
def capInsertedChars (cap existingLen : Nat) (clean : List Char) : List Char :=
  if existingLen ≥ cap then []
  else
    let rem := cap - existingLen
    let cleanArr := clean.toArray
    if cleanArr.size ≤ rem then clean
    else
      let snapped := snapToGraphemeStart cleanArr rem
      let keep := if snapped == 0 then rem else snapped
      clean.take keep

def insertText (st : PaletteState) (raw : String) : PaletteState :=
  if !st.isOpen then st
  else
    let clean := normalizePaletteChars raw.toList
    if clean.isEmpty then { st with preedit := "", imeCaret := {} }
    else if st.selectedAll then
      let capped := capInsertedChars 240 0 clean
      { st with
        query := String.ofList capped
        preedit := ""
        scrollRemainder := 0
        selectedIdx := 0
        selectedAll := false
        cursor := none
        imeCaret := {} }
    else
      let cs := st.query.toList
      let ins := capInsertedChars 240 cs.length clean
      if ins.isEmpty then { st with preedit := "", imeCaret := {} }
      else
        let cur := st.effectiveCursor
        let merged := cs.take cur ++ ins ++ cs.drop cur
        let mergedArr := merged.toArray
        let nextCur := snapToGraphemeEnd mergedArr (min merged.length (cur + ins.length))
        { st with
          query := String.ofList merged
          preedit := ""
          scrollRemainder := 0
          selectedIdx := 0
          selectedAll := false
          cursor := canonicalCursor merged.length nextCur
          imeCaret := {} }

def setPreedit (st : PaletteState) (pre : String) : PaletteState :=
  if !st.isOpen then st
  else
    let norm := String.ofList (normalizePaletteChars pre.toList)
    { st with preedit := norm, imeCaret := {} }

/-- Set the preedit and place `imeCaret` from raw Wayland `cursor_begin` / `cursor_end` UTF-8 byte offsets. -/
def setPreeditWithCaret (st : PaletteState) (pre : String) (cb ce : Int) : PaletteState :=
  if !st.isOpen then st
  else
    let (norm, caret) := ImeCaret.fromRawPreedit (fun s => String.ofList (normalizePaletteChars s.toList)) pre cb ce
    { st with preedit := norm, imeCaret := caret }

/-- Apply an atomic Wayland `zwp_text_input_v3` `done` batch in protocol order (`delete_surrounding_text`
in UTF-8 bytes snapped to UAX #29 grapheme boundaries -> `commit_string` -> `preedit_string`),
replacing any active `selectedAll` selection on non-empty commit or preedit (`W10-1`). -/
def applyImeBatch (st : PaletteState) (delBefore delAfter : Nat)
    (commitStr preeditStr : String) : PaletteState :=
  if !st.isOpen then st
  else
    let base : PaletteState :=
      if delBefore == 0 && delAfter == 0 then
        if !commitStr.isEmpty then st.insertText commitStr
        else if st.selectedAll && !preeditStr.isEmpty then
          { st with query := "", preedit := "", scrollRemainder := 0, selectedIdx := 0, selectedAll := false, cursor := none, imeCaret := {} }
        else st
      else
        let cs := st.query.toList
        let arr := cs.toArray
        let cur := st.effectiveCursor
        let (lo, hi) :=
          if st.selectedAll then (0, arr.size)
          else
            let nBefore := coveredUtf8Scalars delBefore (cs.take cur).reverse
            let nAfter := coveredUtf8Scalars delAfter (cs.drop cur)
            (snapToGraphemeStart arr (cur - nBefore),
              snapToGraphemeEnd arr (min arr.size (cur + nAfter)))
        let nextCs := cs.take lo ++ cs.drop hi
        let spliced : PaletteState := {
          st with
          query := String.ofList nextCs
          preedit := ""
          scrollRemainder := 0
          selectedIdx := 0
          selectedAll := false
          cursor := canonicalCursor nextCs.length lo
          imeCaret := {}
        }
        if commitStr.isEmpty then spliced else spliced.insertText commitStr
    base.setPreedit preeditStr

/-- Apply an IME `done` batch, then place `imeCaret` from the raw preedit's Wayland UTF-8 cursor bytes. -/
def applyImeBatchWithCaret (st : PaletteState) (delBefore delAfter : Nat)
    (commitStr preeditStr : String) (cb ce : Int) : PaletteState :=
  let next := st.applyImeBatch delBefore delAfter commitStr preeditStr
  if !next.isOpen || next.preedit.isEmpty then { next with imeCaret := {} }
  else
    let (_, caret) := ImeCaret.fromRawPreedit (fun s => String.ofList (normalizePaletteChars s.toList)) preeditStr cb ce
    { next with imeCaret := caret }

/-- Step `selectedIdx` via mouse wheel / touchpad vertical scroll over an open Command Palette. -/
def onScroll (st : PaletteState) (filteredCount : Nat) (dySub : Int) : PaletteState :=
  if !st.isOpen || filteredCount == 0 || dySub == 0 then st
  else
    let cur := min st.selectedIdx (filteredCount - 1)
    let total := st.scrollRemainder + dySub
    let step := Int.ofNat (pxToSub 42)
    let rows := total.tdiv step
    let next := min (filteredCount - 1) (Int.ofNat cur + rows).toNat
    let residual := total - rows * step
    let outward := (next == 0 && residual < 0) || (next == filteredCount - 1 && residual > 0)
    { st with selectedIdx := next, scrollRemainder := if outward then 0 else residual }

/-- Pure key reducer while open (or shortcut check when closed).
`PageUp`/`PageDown` step `selectedIdx` by `max 1 pageStep` (matching visible rows, `W11-3`).
Returns `(nextState, activatedItem?, consumed)`. -/
def onKey (st : PaletteState) (filtered : Array PaletteItem) (sym mods : UInt32)
    (isRepeat : Bool := false) (pageStep : Nat := 9) : PaletteState × Option PaletteItem × Bool :=
  let kmods := maskKeyMods mods
  let shift := (kmods &&& 1) != 0
  let ctrl := (kmods &&& 2) != 0
  let alt := (kmods &&& 4) != 0
  let logo := (kmods &&& 8) != 0
  let primary := (ctrl || logo) && !alt
  let wordMod := (ctrl || alt) && !logo
  let lower := if 0x41 ≤ sym && sym ≤ 0x5a then sym + 0x20 else sym
  -- Toggle on Cmd/Ctrl+K (`0x6b`) or Cmd/Ctrl+Shift+F (`0x66`)
  if (primary && !shift && lower == 0x6b) || (primary && shift && lower == 0x66) then
    if isRepeat then (st, none, st.isOpen)
    else if st.isOpen then (st.close, none, true)
    else (st.openFresh, none, true)
  else if !st.isOpen then
    (st, none, false)
  else if !st.preedit.isEmpty &&
      (sym == 0xff1b || sym == 0xff08 || sym == 0xffff ||
       (primary && !shift && lower == 0x75) || (ctrl && !alt && !logo && !shift && lower == 0x77)) then
    ({ st with preedit := "", imeCaret := {} }, none, true)
  else
    let count := filtered.size
    let clamped := if count == 0 then 0 else min st.selectedIdx (count - 1)
    let cs := st.query.toList
    let arr := cs.toArray
    let cur := st.effectiveCursor
    if sym == 0xff1b then
      (st.close, none, true)
    else if sym == 0xff0d || sym == 0xff8d then
      (st.close, filtered[clamped]?, true)
    else if sym == 0xff52 || sym == 0xff97 then
      let next := if count == 0 then 0 else (clamped + count - 1) % count
      ({ st with scrollRemainder := 0, selectedIdx := next }, none, true)
    else if sym == 0xff54 || sym == 0xff99 then
      let next := if count == 0 then 0 else (clamped + 1) % count
      ({ st with scrollRemainder := 0, selectedIdx := next }, none, true)
    else if sym == 0xff55 || sym == 0xff9a then
      let step := max 1 pageStep
      ({ st with scrollRemainder := 0, selectedIdx := clamped - min step clamped }, none, true)
    else if sym == 0xff56 || sym == 0xff9b then
      let step := max 1 pageStep
      ({ st with scrollRemainder := 0, selectedIdx := if count == 0 then 0 else min (count - 1) (clamped + step) }, none, true)
    else if sym == 0xff50 || sym == 0xff95 then
      if arr.isEmpty || ctrl then ({ st with scrollRemainder := 0, selectedIdx := 0 }, none, true)
      else ({ st with selectedAll := false, cursor := canonicalCursor arr.size 0 }, none, true)
    else if sym == 0xff57 || sym == 0xff9c then
      if arr.isEmpty || ctrl then
        ({ st with scrollRemainder := 0, selectedIdx := if count == 0 then 0 else count - 1 }, none, true)
      else
        ({ st with selectedAll := false, cursor := none }, none, true)
    else if sym == 0xff51 || sym == 0xff96 then
      let nextCur :=
        if st.selectedAll || (logo && !ctrl && !alt) then 0
        else if wordMod then prevWordGraphemePos arr cur
        else prevGraphemePos arr cur
      ({ st with selectedAll := false, cursor := canonicalCursor arr.size nextCur }, none, true)
    else if sym == 0xff53 || sym == 0xff98 then
      let nextCur :=
        if st.selectedAll || (logo && !ctrl && !alt) then arr.size
        else if wordMod then nextWordGraphemePos arr cur
        else nextGraphemePos arr cur
      ({ st with selectedAll := false, cursor := canonicalCursor arr.size nextCur }, none, true)
    else if primary && !shift && lower == 0x61 then
      ({ st with selectedAll := !st.query.isEmpty, cursor := none }, none, true)
    else if ctrl && !alt && !logo && !shift && lower == 0x65 then
      ({ st with selectedAll := false, cursor := none }, none, true)
    else
      let isCtrlU := primary && !shift && lower == 0x75
      let isCtrlW := ctrl && !alt && !logo && !shift && lower == 0x77
      if sym == 0xff08 || isCtrlU || isCtrlW then
        if st.selectedAll then
          ({ st with query := "", scrollRemainder := 0, selectedIdx := 0, selectedAll := false, cursor := none }, none, true)
        else if isCtrlU || (sym == 0xff08 && logo && !ctrl && !alt) then
          let nextCs := cs.drop (snapToGraphemeEnd arr cur)
          ({ st with
            query := String.ofList nextCs
            scrollRemainder := 0
            selectedIdx := 0
            selectedAll := false
            cursor := canonicalCursor nextCs.length 0 }, none, true)
        else if cur == 0 then
          (st, none, true)
        else
          let prev :=
            if isCtrlW || (sym == 0xff08 && wordMod) then prevWordGraphemePos arr cur
            else prevGraphemePos arr cur
          let endCur := snapToGraphemeEnd arr cur
          let nextCs := cs.take prev ++ cs.drop endCur
          ({ st with
            query := String.ofList nextCs
            scrollRemainder := 0
            selectedIdx := 0
            selectedAll := false
            cursor := canonicalCursor nextCs.length prev }, none, true)
      else if sym == 0xffff then
        if st.selectedAll then
          ({ st with query := "", scrollRemainder := 0, selectedIdx := 0, selectedAll := false, cursor := none }, none, true)
        else if cur ≥ arr.size then
          (st, none, true)
        else
          let startCur := snapToGraphemeStart arr cur
          let nxt := if wordMod then nextWordGraphemePos arr cur else nextGraphemePos arr cur
          let nextCs := cs.take startCur ++ cs.drop nxt
          ({ st with
            query := String.ofList nextCs
            scrollRemainder := 0
            selectedIdx := 0
            selectedAll := false
            cursor := canonicalCursor nextCs.length startCur }, none, true)
      else
        (st, none, true)

end PaletteState

/-- Shared `12px` (`768 SubPx`) horizontal ellipsis advance used by `paletteVisibleTailStart`,
`paletteVisibleWindow`, and `PaletteState.clickAtPx` (`W10-1`, Quorum `S2-W10-1-M2` cure). -/
@[inline] def paletteEllipsisAdvanceSub : SubPx := pxToSub 12

/-- Proportional `SubPx` (`1/64` px) advance estimate per base scalar for `IBM Plex Sans 14px`
query tail-windowing and click-to-caret inside `CommandPalette` (`W8-3` / `W10-1`). -/
@[inline] def estimatePaletteCharSub (c : Char) : SubPx :=
  if c == 'i' || c == 'l' || c == 'I' || c == '1' || c == '!' || c == '.' ||
      c == ',' || c == ':' || c == ';' || c == '|' || c == '\'' || c == '`' || c == ' ' then
    256
  else if c == 'j' || c == 'f' || c == 't' || c == 'r' || c == '(' || c == ')' ||
      c == '[' || c == ']' || c == '{' || c == '}' || c == '-' then
    352
  else if c == 'W' || c == 'M' then
    864
  else if c == 'w' || c == 'm' || c == '@' || c == '%' then
    736
  else if c == '…' then
    paletteEllipsisAdvanceSub
  else if c.toNat ≥ 0x1100 then
    1152
  else
    512

/-- Step backward across UAX #29 grapheme clusters from the end of `chars` while `used + adv ≤ budgetSub`
(admitting at least one cluster when `cur > 0` and `budgetSub > 0`). -/
def paletteTailBackAux (chars : Array Char) (cur used budgetSub : SubPx) (admitted : Bool) :
    Nat → Nat
  | 0 => cur
  | fuel + 1 =>
    if cur == 0 then 0
    else
      let prev := prevGraphemePos chars cur
      if prev ≥ cur then cur
      else
        let adv := estimatePaletteCharSub chars[prev]!
        if used + adv ≤ budgetSub || (!admitted && budgetSub > 0) then
          paletteTailBackAux chars prev (used + adv) budgetSub true fuel
        else
          cur

/-- Compute the UAX #29 grapheme-aligned tail start scalar `(tailStart, hasLeadingEllipsis)` so the
trailing query + CJK-safe preedit + `2px` caret (`+4px` slack) remain strictly inside `queryWSub` (`W8-3`). -/
def paletteVisibleTailStart (chars : Array Char) (queryWSub : SubPx) (preeditLen : Nat := 0) :
    Nat × Bool :=
  let n := chars.size
  if n == 0 then (0, false)
  else
    let caretAndPre : SubPx := pxToSub 6 + preeditLen * pxToSub 16
    let rawBudget : SubPx := if queryWSub > caretAndPre then queryWSub - caretAndPre else pxToSub 12
    let fullBudget : SubPx := max (pxToSub 12) ((rawBudget * 15) / 16)
    let s0 := paletteTailBackAux chars n 0 fullBudget false n
    if s0 == 0 then (0, false)
    else
      let ellW : SubPx := pxToSub 12
      let scrolledBudget : SubPx := if fullBudget > ellW then fullBudget - ellW else fullBudget / 2
      let s1 := paletteTailBackAux chars n 0 scrolledBudget false n
      (s1, s1 > 0)

/-- Step backward across UAX #29 grapheme clusters from `cur` while `used + adv ≤ budgetSub`
(admitting at least one cluster when `cur > 0` and `budgetSub > 0`), returning `(winStart, usedSub)`. -/
def paletteWindowBackAux (chars : Array Char) (cur used budgetSub : SubPx) (admitted : Bool) :
    Nat → Nat × SubPx
  | 0 => (cur, used)
  | fuel + 1 =>
    if cur == 0 then (0, used)
    else
      let prev := prevGraphemePos chars cur
      if prev ≥ cur then (cur, used)
      else
        let adv := estimatePaletteCharSub chars[prev]!
        if used + adv ≤ budgetSub || (!admitted && budgetSub > 0) then
          paletteWindowBackAux chars prev (used + adv) budgetSub true fuel
        else
          (cur, used)

/-- Step forward across UAX #29 grapheme clusters from `cur` while `used + adv ≤ budgetSub`. -/
def paletteWindowFwdAux (chars : Array Char) (cur used budgetSub : SubPx) :
    Nat → Nat
  | 0 => min cur chars.size
  | fuel + 1 =>
    if cur ≥ chars.size then chars.size
    else
      let nxt := nextGraphemePos chars cur
      if nxt ≤ cur then chars.size
      else
        let adv := estimatePaletteCharSub chars[cur]!
        if used + adv ≤ budgetSub then
          paletteWindowFwdAux chars nxt (used + adv) budgetSub fuel
        else
          cur

/-- Compute the UAX #29 grapheme-aligned visible scalar window `(winStart, winEnd, hasLeadingEllipsis)`
around `cursor` inside `queryWSub` (`W10-1`). -/
def paletteVisibleWindow (chars : Array Char) (cursor : Nat) (queryWSub : SubPx)
    (preeditLen : Nat := 0) : Nat × Nat × Bool :=
  let n := chars.size
  let cur := snapToGraphemeStart chars (min cursor n)
  if n == 0 then (0, 0, false)
  else
    let caretAndPre : SubPx := pxToSub 6 + preeditLen * pxToSub 16
    let rawBudget : SubPx := if queryWSub > caretAndPre then queryWSub - caretAndPre else pxToSub 12
    let fullBudget : SubPx := max (pxToSub 12) ((rawBudget * 15) / 16)
    let (s0, used0) := paletteWindowBackAux chars cur 0 fullBudget false cur
    if s0 == 0 then
      let end0 := paletteWindowFwdAux chars cur used0 fullBudget (n - cur)
      (0, end0, false)
    else
      let ellW : SubPx := paletteEllipsisAdvanceSub
      let scrolledBudget : SubPx := if fullBudget > ellW then fullBudget - ellW else fullBudget / 2
      let (s1, used1) := paletteWindowBackAux chars cur 0 scrolledBudget false cur
      let end1 := paletteWindowFwdAux chars cur used1 scrolledBudget (n - cur)
      (s1, end1, s1 > 0)

/-- Build UAX #29 grapheme-aligned `(scalarIdx, xSub)` caret stops across `[idx, winEnd]` (`W10-1`). -/
def paletteGraphemeStopsAux (chars : Array Char) (winEnd idx curX : Nat) :
    Nat → List (Nat × SubPx)
  | 0 => [(min idx (min chars.size winEnd), curX)]
  | fuel + 1 =>
    let cap := min chars.size winEnd
    if idx ≥ cap then [(cap, curX)]
    else
      let nxt := nextGraphemePos chars idx
      let adv := estimatePaletteCharSub chars[idx]!
      if nxt ≤ idx || nxt > cap then [(cap, curX)]
      else (idx, curX) :: paletteGraphemeStopsAux chars winEnd nxt (curX + adv) fuel

/-- Select the `(scalarIdx, xSub)` stop nearest `targetSub` (ties advance rightward / forward, `W10-1`). -/
def nearestPaletteStopAux (targetSub bestIdx bestX bestDist : Nat) :
    List (Nat × SubPx) → Nat
  | [] => bestIdx
  | (s, x) :: rest =>
    let dist := max x targetSub - min x targetSub
    let better :=
      dist < bestDist ||
      (dist == bestDist && (x > bestX || (x == bestX && s > bestIdx)))
    if better then nearestPaletteStopAux targetSub s x dist rest
    else nearestPaletteStopAux targetSub bestIdx bestX bestDist rest

/-- Position `PaletteState`'s caret by clicking at `queryRelXPx` relative to `queryBox`'s left edge (`W10-1`). -/
def PaletteState.clickAtPx (st : PaletteState) (queryRelXPx : Int)
    (queryWSub : SubPx := defaultPaletteQueryWSub) : PaletteState :=
  if !st.isOpen then st
  else
    let chars := st.query.toList.toArray
    if chars.isEmpty then { st with selectedAll := false, cursor := none }
    else
      let cur := st.effectiveCursor
      let showPill := st.selectedAll && st.preedit.isEmpty
      let (winStart, winEnd, hasEll) :=
        if showPill then (0, chars.size, false)
        else paletteVisibleWindow chars cur queryWSub st.preedit.length
      let baseX : SubPx :=
        if showPill then pxToSub 3
        else if hasEll then paletteEllipsisAdvanceSub
        else 0
      let stops := paletteGraphemeStopsAux chars winEnd winStart baseX (winEnd - winStart)
      let targetSub : Nat := (max 0 (queryRelXPx * Int.ofNat subPerPx)).toNat
      let rawIdx := match stops with
        | [] => 0
        | (s0, x0) :: rest =>
          let d0 := max x0 targetSub - min x0 targetSub
          nearestPaletteStopAux targetSub s0 x0 d0 rest
      let snapped := snapToGraphemeStart chars (min chars.size rawIdx)
      { st with
        selectedAll := false
        cursor := PaletteState.canonicalCursor chars.size snapped }

/-- Position `PaletteState`'s caret using exact HarfBuzz-shaped `InlineRun` advances with
`[winStart, winEnd]` window filtering, `3px` `selectedAll` pill compensation, and `O(N)` bitmap
cluster-stop deduplication (`W11-3`). -/
def PaletteState.clickAtShapedRuns (st : PaletteState) (queryRelXPx : Int) (runs : List InlineRun)
    (winStart : Nat := 0) (baseX : SubPx := 0) (winEnd : Option Nat := none) : PaletteState :=
  if !st.isOpen then st
  else
    let chars := st.query.toList.toArray
    if chars.isEmpty then { st with selectedAll := false, cursor := none }
    else
      let pillSub : Int :=
        if st.selectedAll && st.preedit.isEmpty then Int.ofNat (pxToSub 3) else 0
      let stops :=
        LeanUI.Kit.SidebarTree.InlineRenameState.stopsFromShapedRunsWindowed
          chars winStart baseX runs winEnd
      let targetSub : Nat := (max 0 (queryRelXPx * Int.ofNat subPerPx - pillSub)).toNat
      let rawIdx := match stops with
        | [] => 0
        | (s0, x0) :: rest =>
          let d0 := max x0 targetSub - min x0 targetSub
          nearestPaletteStopAux targetSub s0 x0 d0 rest
      let snapped := snapToGraphemeStart chars (min chars.size rawIdx)
      { st with
        selectedAll := false
        cursor := PaletteState.canonicalCursor chars.size snapped }

/-- Exact maximum visible result rows (`[1, 9]`) rendered by `buildCommandPaletteWidget` for
viewport height `vpHeightPx` (`W11-3`, shared with `PageUp`/`PageDown` stepping). -/
@[inline] def paletteMaxVisibleRows (vpHeightPx : Nat) : Nat :=
  let availListPx : Nat := vpHeightPx - min vpHeightPx 210
  max 1 (min 9 (availListPx / 44))

/-- Build the `560px` Command Palette full-viewport scrim + modal card `WidgetNode`. -/
def buildCommandPaletteWidget (theme : LeanUI.Theme) (vpWidthPx vpHeightPx : Nat)
    (st : PaletteState) (filtered : Array PaletteItem) : WidgetNode :=
  let pal := theme.palette
  let vpW : SubPx := pxToSub (max 1 vpWidthPx)
  let vpH : SubPx := pxToSub (max 1 vpHeightPx)
  let cardW : SubPx := min (pxToSub 560) (if vpWidthPx > 48 then pxToSub (vpWidthPx - 48) else vpW)
  let innerW : SubPx := if cardW > pxToSub 16 then cardW - pxToSub 16 else cardW
  let topPad : SubPx := min (pxToSub 84) (vpH / 7)
  let maxVisible : Nat := paletteMaxVisibleRows vpHeightPx
  let count := filtered.size
  let clampedSel : Nat := if count == 0 then 0 else min st.selectedIdx (count - 1)
  let scrollStart : Nat := if clampedSel >= maxVisible then clampedSel + 1 - maxVisible else 0
  let visibleItems := (filtered.toList.drop scrollStart).take maxVisible

  let small := captionText theme pal.textMuted
  let faintSmall : TextStyle := { small with color := pal.textFaint }
  let monoSmall : TextStyle := tabularMonoText theme 11 16 pal.textMuted
  let queryW : SubPx := if innerW > pxToSub 92 then innerW - pxToSub 92 else pxToSub 40
  let queryStyle : TextStyle := {
    (uiText theme (if st.query.isEmpty && st.preedit.isEmpty then pal.textMuted else pal.textPrimary)) with
    sizeSub := pxToSub 14, lineHeightSub := pxToSub 20
  }
  let caret : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0 |>.withFixedSize (pxToSub 2) (pxToSub 16))
      pal.accent (CornerRadii.uniform (pxToSub 1)) BorderStyle.none []
  let preeditStyle : TextStyle := { queryStyle with color := pal.accent, underline := true }
  let ellStyle : TextStyle := { queryStyle with color := pal.textMuted }
  let queryContent : List WidgetNode :=
    if st.query.isEmpty && st.preedit.isEmpty then
      [caret, measuredLabel (pxToSub 20) [unshapedRun queryStyle st.placeholder]]
    else if st.selectedAll && st.preedit.isEmpty then
      let pillInnerW := if queryW > pxToSub 8 then queryW - pxToSub 8 else queryW
      [WidgetNode.rrect
        (BoxStyle.row 0 |>.withAlign .center |>.withPadding (Edges.xy (pxToSub 3) 0))
        pal.accentMuted (CornerRadii.uniform (pxToSub 3)) BorderStyle.none
        [WidgetNode.text
          { (BoxStyle.row 0 |>.withFixedSize pillInnerW (pxToSub 20)) with clip := true }
          (pxToSub 20) [unshapedRun queryStyle st.query]]]
    else
      let qList := st.query.toList
      let qChars := qList.toArray
      let cur := st.effectiveCursor
      if cur ≥ qChars.size then
        let (tailStart, hasEll) :=
          if st.selectedAll || qChars.isEmpty then (0, false)
          else paletteVisibleTailStart qChars queryW st.preedit.length
        let visibleQuery := String.ofList (qList.drop tailStart)
        let ellRuns := if hasEll then [unshapedRun ellStyle "…"] else []
        let baseRuns := if visibleQuery.isEmpty || st.selectedAll then [] else [unshapedRun queryStyle visibleQuery]
        let (preBefore, preAfter) := st.imeCaret.splitPreedit st.preedit
        let preBeforeRuns := if preBefore.isEmpty then [] else [unshapedRun preeditStyle preBefore]
        let preAfterRuns := if preAfter.isEmpty then [] else [unshapedRun preeditStyle preAfter]
        let caretNode := if st.imeCaret.hidden then [] else [caret]
        (if ellRuns ++ baseRuns ++ preBeforeRuns == [] then []
         else [measuredLabel (pxToSub 20) (ellRuns ++ baseRuns ++ preBeforeRuns)]) ++
          caretNode ++
          (if preAfterRuns.isEmpty then [] else [measuredLabel (pxToSub 20) preAfterRuns])
      else
        let (winStart, winEnd, hasEll) :=
          if st.selectedAll || qChars.isEmpty then (0, qChars.size, false)
          else paletteVisibleWindow qChars cur queryW st.preedit.length
        let beforeStr :=
          if st.selectedAll || cur ≤ winStart then ""
          else String.ofList ((qList.take cur).drop winStart)
        let afterStr :=
          if st.selectedAll || winEnd ≤ cur then ""
          else String.ofList ((qList.take winEnd).drop cur)
        let ellRuns := if hasEll then [unshapedRun ellStyle "…"] else []
        let beforeRuns := if beforeStr.isEmpty then [] else [unshapedRun queryStyle beforeStr]
        let (preBefore, preAfter) := st.imeCaret.splitPreedit st.preedit
        let preBeforeRuns := if preBefore.isEmpty then [] else [unshapedRun preeditStyle preBefore]
        let preAfterRuns := if preAfter.isEmpty then [] else [unshapedRun preeditStyle preAfter]
        let afterRuns := if afterStr.isEmpty then [] else [unshapedRun queryStyle afterStr]
        let leadList := ellRuns ++ beforeRuns ++ preBeforeRuns
        let tailList := preAfterRuns ++ afterRuns
        let caretNode := if st.imeCaret.hidden then [] else [caret]
        (if leadList.isEmpty then [] else [measuredLabel (pxToSub 20) leadList]) ++
          caretNode ++
          (if tailList.isEmpty then [] else [measuredLabel (pxToSub 20) tailList])

  let queryBox : WidgetNode :=
    WidgetNode.box
      { (BoxStyle.row (pxToSub 2) |>.withAlign .center |>.withFixedSize queryW (pxToSub 24)) with clip := true }
      queryContent

  let escBadge : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0 |>.withAlign .center |>.withJustify .center |>.withFixedSize (pxToSub 34) (pxToSub 22))
      pal.surface (CornerRadii.uniform theme.radiusSm)
      (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
      [measuredLabel (pxToSub 16) [unshapedRun faintSmall "Esc"]]

  let searchBar : WidgetNode :=
    WidgetNode.box
      (BoxStyle.row (pxToSub 10)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 14) 0)
        |>.withFixedSize cardW (pxToSub 46))
      [icon "search" pal.textMuted 15, queryBox, escBadge]

  let divider : WidgetNode :=
    WidgetNode.box (BoxStyle.row 0 |>.withFixedSize cardW (pxToSub 1) |>.withBg pal.borderSubtle) []

  let rowH : SubPx := pxToSub 42
  let listNodes : List WidgetNode :=
    if visibleItems.isEmpty then
      let emptyMsg :=
        if st.query.isEmpty then "Type to search…"
        else s!"No matches for \"{st.query}\""
      [WidgetNode.box
        (BoxStyle.row 0 |>.withAlign .center |>.withJustify .center |>.withFixedSize innerW (pxToSub 68))
        [measuredLabel (pxToSub 18) [unshapedRun (uiText theme pal.textMuted) emptyMsg]]]
    else
      visibleItems.mapIdx fun i row =>
        let absIdx := scrollStart + i
        let isSelected := absIdx == clampedSel
        let rowBg : Color :=
          if isSelected then
            if theme.isDark then withAlpha pal.textPrimary 0x18
            else withAlpha pal.textStrong 0x0F
          else 0x00000000
        let hasShortcut := !row.shortcut.isEmpty
        let badgeW : SubPx := if hasShortcut then pxToSub 56 else if isSelected then pxToSub 22 else 0
        let textW : SubPx := if innerW > pxToSub 48 + badgeW then innerW - pxToSub 48 - badgeW else pxToSub 40
        let titleStyle : TextStyle :=
          uiText theme (if isSelected then pal.textStrong else pal.textPrimary) (if isSelected then 500 else 400)
        let titleNode : WidgetNode :=
          WidgetNode.text
            { (BoxStyle.row 0 |>.withFixedSize textW (pxToSub 18)) with clip := true }
            (pxToSub 18) [unshapedRun titleStyle row.title]
        let textChildren : List WidgetNode :=
          if row.subtitle.isEmpty then [titleNode]
          else
            let subNode : WidgetNode :=
              WidgetNode.text
                { (BoxStyle.row 0 |>.withFixedSize textW (pxToSub 15)) with clip := true }
                (pxToSub 15) [unshapedRun small row.subtitle]
            [titleNode, subNode]
        let textCol : WidgetNode :=
          WidgetNode.box
            (BoxStyle.col (pxToSub 1)
              |>.withJustify .center
              |>.withFixedSize textW (if row.subtitle.isEmpty then pxToSub 20 else pxToSub 34))
            textChildren
        let trailing : List WidgetNode :=
          if hasShortcut then
            [WidgetNode.rrect
              (BoxStyle.row 0
                |>.withAlign .center |>.withJustify .center
                |>.withPadding (Edges.xy (pxToSub 6) 0)
                |>.withFixedSize (pxToSub 48) (pxToSub 20))
              pal.surface (CornerRadii.uniform theme.radiusSm)
              (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
              [measuredLabel (pxToSub 16) [unshapedRun monoSmall row.shortcut]]]
          else if isSelected then
            [measuredLabel (pxToSub 16) [unshapedRun faintSmall "↵"]]
          else []
        let icColor := row.iconColor.getD (if isSelected then pal.textStrong else pal.textMuted)
        let hitId := paletteRowHitBase + absIdx
        WidgetNode.focusable hitId <|
          WidgetNode.rrect
            (BoxStyle.row (pxToSub 10)
              |>.withAlign .center
              |>.withPadding (Edges.xy (pxToSub 10) 0)
              |>.withFixedSize innerW rowH)
            rowBg (CornerRadii.uniform (pxToSub 7)) BorderStyle.none
            ([icon row.icon icColor 15, textCol] ++ trailing)
            (some hitId)

  let listContentH : SubPx :=
    if visibleItems.isEmpty then pxToSub 68
    else visibleItems.length * rowH + (visibleItems.length - 1) * pxToSub 2
  let listBox : WidgetNode :=
    WidgetNode.box
      (BoxStyle.col (pxToSub 2)
        |>.withPadding (Edges.xy (pxToSub 8) (pxToSub 6))
        |>.withFixedSize cardW (listContentH + pxToSub 12))
      listNodes

  let countLabel :=
    if count == 0 then "0 matches"
    else if count == 1 then "1 match"
    else s!"{count} matches"
  let footer : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0
        |>.withAlign .center
        |>.withJustify .spaceBetween
        |>.withPadding (Edges.xy (pxToSub 14) 0)
        |>.withFixedSize cardW (pxToSub 28))
      0x00000000 CornerRadii.zero
      { widths := Edges.trbl theme.borderWidth 0 0 0, color := pal.borderSubtle }
      [measuredLabel (pxToSub 16) [unshapedRun faintSmall "↑↓ Navigate   ↵ Open   Esc Close"],
       measuredLabel (pxToSub 16) [unshapedRun monoSmall countLabel]]

  let cardH : SubPx := pxToSub 46 + pxToSub 1 + listContentH + pxToSub 12 + pxToSub 28 + pxToSub 2
  let sh : ShadowStyle := {
    offsetX := 0, offsetY := Int.ofNat (pxToSub 12), blur := pxToSub 26, spread := 0, color := pal.shadowColor
  }
  let cardBg : Color := if theme.isDark then 0x1E1E1ED8 else 0xF6F6F4EE
  let card : WidgetNode :=
    WidgetNode.focusable paletteCardHitId <|
      WidgetNode.box
        (BoxStyle.col 0
          |>.withFixedSize cardW cardH
          |>.withBg cardBg
          |>.withRadius theme.radiusLg
          |>.withBorder theme.borderWidth pal.border
          |>.withShadow sh)
        [searchBar, divider, listBox, footer]
        (some paletteCardHitId)
  WidgetNode.box
    (BoxStyle.col 0
      |>.withAlign .center
      |>.withPadding (Edges.trbl topPad 0 0 0)
      |>.withFixedSize vpW vpH
      |>.withBg (if theme.isDark then 0x00000048 else 0x00000022))
    [card]

end LeanUI.Kit.CommandPalette
