import LeanUI.Defs
/-!
# LeanUI.Kernel — pure layout, rounding, damage, hit-test, focus and atlas kernels

Signatures here are frozen for the campaign; `LeanUI/Spec/*` states contracts over them.
-/
namespace LeanUI

/-! ## Flex main-axis distribution -/

/-- Cumulative share of `free` owed to the first `acc` grow units out of `total`. -/
@[inline] def cumShare (free total acc : Nat) : Nat :=
  if total = 0 then 0 else free * acc / total

/-- Split `free` across grow weights. Each child gets the difference of consecutive
cumulative shares, so rounding never loses or invents a sub-unit. -/
def distribute (free total : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | acc, g :: gs => (cumShare free total (acc + g) - cumShare free total acc)
      :: distribute free total (acc + g) gs

@[inline] def clampNat (lo hi v : Nat) : Nat := max lo (min hi v)

/-- Main sizes for one flex line of `avail` sub-units (single pass, clamp after grow). -/
def flexMain (avail : Nat) (items : List FlexItem) : List Nat :=
  let bases := items.map (·.basis)
  let grows := items.map (·.grow)
  let free := avail - bases.sum
  let extra := distribute free grows.sum 0 grows
  (items.zip extra).map fun (it, e) => clampNat it.minMain it.maxMain (it.basis + e)

/-- Shrink sizes for one overflowing flex line: distributes deficit `(bases.sum - avail)` across `weights`, clamped to `minMain`. -/
def flexApplyShrink : List FlexItem → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | it :: its, c :: cs => clampNat it.minMain it.maxMain (it.basis - c) :: flexApplyShrink its cs

def flexShrink (avail : Nat) (items : List FlexItem) (weights : List Nat) : List Nat :=
  let bases := items.map (·.basis)
  let deficit := bases.sum - avail
  let cut := distribute deficit weights.sum 0 weights
  flexApplyShrink items cut

/-- Freeze items whose grow share hits `maxMain`, then redistribute the remaining space across the unfrozen items. -/
def flexFreezeBase : List FlexItem → List Bool → List Nat
  | [], _ => []
  | _, [] => []
  | it :: its, f :: fs => (if f then it.maxMain else it.basis) :: flexFreezeBase its fs

def flexFreezeGrow : List FlexItem → List Bool → List Nat
  | [], _ => []
  | _, [] => []
  | it :: its, f :: fs => (if f then 0 else it.grow) :: flexFreezeGrow its fs

def flexApplyRedistribute : List FlexItem → List Bool → List Nat → List Nat
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | it :: its, f :: fs, e :: es =>
    clampNat it.minMain it.maxMain ((if f then it.maxMain else it.basis) + e) ::
      flexApplyRedistribute its fs es

def flexRedistribute (avail : Nat) (items : List FlexItem) (frozen : List Bool) : List Nat :=
  let bases1 := flexFreezeBase items frozen
  let grows1 := flexFreezeGrow items frozen
  let free1 := avail - bases1.sum
  let extra1 := distribute free1 grows1.sum 0 grows1
  flexApplyRedistribute items frozen extra1

def flexMainClamped (avail : Nat) (items : List FlexItem) : List Nat :=
  let bases := items.map (·.basis)
  let grows := items.map (·.grow)
  let free0 := avail - bases.sum
  let extra0 := distribute free0 grows.sum 0 grows
  let frozen := (items.zip extra0).map fun (it, e) => it.maxMain ≤ it.basis + e
  flexRedistribute avail items frozen

/-! ## Device-pixel rounding -/

/-- Round a logical `Sub` coordinate to the nearest device pixel at `scale120` (ties up). -/
@[inline] def roundDev (scale120 : Nat) (v : Int) : Int :=
  (v * scale120 + (subPerPx * scaleDen / 2 : Nat)) / (subPerPx * scaleDen : Nat)

/-- Round a rect by its edges (not its size), so shared edges stay shared. -/
@[inline] def roundRect (scale120 : Nat) (r : Rect) : Rect :=
  let x0 := roundDev scale120 r.x
  let y0 := roundDev scale120 r.y
  { x := x0, y := y0, w := roundDev scale120 r.right - x0, h := roundDev scale120 r.bottom - y0 }

/-- Largest device pixel boundary at or below a logical coordinate. -/
@[inline] def floorDev (scale120 : Nat) (v : Int) : Int :=
  (v * scale120) / (subPerPx * scaleDen : Nat)

/-- Smallest device pixel boundary at or above a logical coordinate. -/
@[inline] def ceilDev (scale120 : Nat) (v : Int) : Int :=
  -((-(v * scale120)) / (subPerPx * scaleDen : Nat))

/-- Round a rect outward, for damage: every partly covered device pixel is included. -/
@[inline] def roundRectOut (scale120 : Nat) (r : Rect) : Rect :=
  let x0 := floorDev scale120 r.x
  let y0 := floorDev scale120 r.y
  { x := x0, y := y0, w := ceilDev scale120 r.right - x0, h := ceilDev scale120 r.bottom - y0 }

/-! ## Damage -/

/-- Bounding box of two rects. -/
@[inline] def Rect.union (a b : Rect) : Rect :=
  let x0 := min a.x b.x
  let y0 := min a.y b.y
  { x := x0, y := y0, w := max a.right b.right - x0, h := max a.bottom b.bottom - y0 }

/-- Add a dirty rect; empty rects never create damage. -/
@[inline] def Damage.add (d : Damage) (r : Rect) : Damage :=
  if r.isEmpty then d else
    match d with
    | none => some r
    | some a => some (a.union r)

/-- Repaint the old and new hovered entities only when hover ownership changes. -/
@[inline] def Damage.addHoverTransition (d : Damage) (rectFor : EntityId → Rect)
    (previous hit : Option EntityId) : Damage :=
  if previous = hit then d
  else
    let oldDamage := previous.elim d (fun old => d.add (rectFor old))
    hit.elim oldDamage (fun next => oldDamage.add (rectFor next))

@[inline] def Damage.covers (d : Damage) (px py : Int) : Bool :=
  match d with
  | none => false
  | some a => a.contains px py

/-- A frame is submitted iff there is damage. -/
@[inline] def needsRedraw (d : Damage) : Bool := d.isSome

/-! ## Hit testing -/

/-- Topmost region containing the point; `regions` is in paint order (last is on top). -/
def hitTest (regions : List (EntityId × Rect)) (px py : Int) : Option EntityId :=
  regions.foldl (fun acc (id, r) => if r.contains px py then some id else acc) none

/-! ## Focus -/

namespace FocusState

/-- May `id` take focus given the current modal traps? -/
@[inline] def admits (s : FocusState) (id : EntityId) : Bool :=
  match s.traps with
  | [] => true
  | t :: _ => t.contains id

/-- Request focus; refused (state unchanged) when a modal trap excludes `id`. -/
@[inline] def request (s : FocusState) (id : EntityId) : FocusState :=
  if s.admits id then { s with owner := some id } else s

@[inline] def blur (s : FocusState) : FocusState := { s with owner := none }

/-- Open a modal: focus is dropped unless the owner is inside the new trap. -/
@[inline] def pushTrap (s : FocusState) (ids : List EntityId) : FocusState :=
  { owner := s.owner.filter ids.contains, traps := ids :: s.traps }

/-- Close the innermost modal; focus is dropped (the caller restores it explicitly). -/
@[inline] def popTrap (s : FocusState) : FocusState :=
  { owner := none, traps := s.traps.drop 1 }

/-- Replace the modal trap stack, dropping `owner` whenever the new innermost trap excludes it. -/
@[inline] def setTraps (s : FocusState) (traps' : List (List EntityId)) : FocusState :=
  let next : FocusState := { s with traps := traps' }
  { next with owner := s.owner.filter next.admits }

/-- The confinement invariant: the owner, if any, is admitted by the top trap. -/
def Confined (s : FocusState) : Prop :=
  ∀ id, s.owner = some id → s.admits id = true

end FocusState

/-! ## Glyph atlas shelf allocator -/

namespace Atlas

/-- Texel rectangle a shelf would hand out for a `w`-wide glyph. -/
@[inline] def slot (s : Shelf) (w h : Nat) : Rect :=
  { x := s.used, y := s.y, w := w, h := h }

/-- First shelf that fits `w × h`, returning the slot and the updated shelf list. -/
def fitShelf (width w h : Nat) : List Shelf → Option (Rect × List Shelf)
  | [] => none
  | s :: rest =>
    if h ≤ s.h ∧ s.used + w ≤ width then
      some (slot s w h, { s with used := s.used + w } :: rest)
    else
      (fitShelf width w h rest).map fun (r, rest') => (r, s :: rest')

/-- Allocate `w × h` texels. `none` means the atlas is full and the state is unchanged. -/
def alloc (a : Atlas) (w h : Nat) : Option (Rect × Atlas) :=
  if w = 0 ∨ h = 0 ∨ w > a.width then none else
    match fitShelf a.width w h a.shelves with
    | some (r, shelves) => some (r, { a with shelves := shelves })
    | none =>
      if a.nextY + h ≤ a.height then
        let s : Shelf := { y := a.nextY, h := h, used := w }
        some ({ x := 0, y := a.nextY, w := w, h := h },
              { a with shelves := a.shelves ++ [s], nextY := a.nextY + h })
      else none

/-- Clear all shelves while preserving atlas dimensions. -/
@[inline] def reset (a : Atlas) : Atlas :=
  { width := a.width, height := a.height, shelves := [], nextY := 0 }

/-- Allocate a `w × h` glyph surrounded by `pad` guard texels on the right and bottom.
Returns the inner `w × h` glyph rect and the updated atlas; the `pad` border is reserved in the shelf. -/
def allocPadded (a : Atlas) (pad w h : Nat) : Option (Rect × Atlas) :=
  if w = 0 ∨ h = 0 then none else
    (a.alloc (w + pad) (h + pad)).map fun (r, a') =>
      ({ x := r.x, y := r.y, w := w, h := h }, a')

/-- Allocate across a page list: places in the first page with room, or appends a fresh `pw × ph` page. -/
def allocPages (pw ph w h : Nat) : List Atlas → Option (Nat × Rect × List Atlas)
  | [] =>
    match ({ width := pw, height := ph } : Atlas).alloc w h with
    | some (r, a') => some (0, r, [a'])
    | none => none
  | a :: rest =>
    match a.alloc w h with
    | some (r, a') => some (0, r, a' :: rest)
    | none =>
      (allocPages pw ph w h rest).map fun (idx, r, rest') => (idx + 1, r, a :: rest')

end Atlas

/-! ## Hash-keyed cache -/

/-- Cache keyed by a finite hash; values are only sound under `CollisionFreeOn`. -/
structure HashCache (β : Type) where
  entries : List (UInt64 × β) := []

namespace HashCache
variable {α β : Type}

@[inline] def insert (c : HashCache β) (hash : α → UInt64) (k : α) (v : β) : HashCache β :=
  { entries := (hash k, v) :: c.entries }

@[inline] def lookup (c : HashCache β) (hash : α → UInt64) (k : α) : Option β :=
  (c.entries.find? (·.1 == hash k)).map (·.2)

end HashCache

@[inline] def scrollLimit (content viewport : Nat) : Nat := content - viewport

@[inline] def scrollStep (content viewport offset : Nat) (delta : Int) : Nat :=
  (max 0 (min (scrollLimit content viewport : Int) ((offset : Int) + delta))).toNat

@[inline] def resizeSub (logicalPixels : Nat) : Nat := logicalPixels * subPerPx

@[inline] def bufferSize (scale120 logicalPixels : Nat) : Nat :=
  (logicalPixels * scale120 + scaleDen - 1) / scaleDen

@[inline] def focusBorder (focused : Bool) (rect : Rect) (color : Color) : Prim :=
  .quad rect 0 0 (if focused then 1 else 0) color

@[inline] def focusBorderDamage (before after : Bool) (rect : Rect) : Damage :=
  if before == after then none else Damage.add none rect

/-- Convert a `SubPx` (`1/64` logical px) hit-region rectangle to a non-empty surface-local
logical-pixel rectangle for `zwp_text_input_v3.set_cursor_rectangle`. -/
@[inline] def subRectToImeLogical (r : Rect) : Rect :=
  { x := r.x / (subPerPx : Int)
    y := r.y / (subPerPx : Int)
    w := max 1 ((r.w + (subPerPx : Int) - 1) / (subPerPx : Int))
    h := max 1 ((r.h + (subPerPx : Int) - 1) / (subPerPx : Int)) }

/-- Resolve the surface-local logical-pixel IME cursor rectangle for either an app-drawn field
(`externalOwner`) or a native focused `LeanUI` text input (`hitRegions` in `SubPx`). -/
def resolveImeCaretRect (externalOwner : EntityId) (textOwner : Option EntityId)
    (external : Option Rect) (hitRegions : List (EntityId × Rect)) : Option Rect :=
  if textOwner == some externalOwner then external
  else match textOwner with
    | some id => (hitRegions.find? (·.1 == id)).map (fun (_, sr) => subRectToImeLogical sr)
    | none => none

/-- Drop transient pointer press / scrollbar drag ownership whenever the window loses focus. -/
@[inline] def retainOnFocus {α : Type} (focused : Bool) (cur : Option α) : Option α :=
  if focused then cur else none

/-- Strip XKB lock bits (such as `XKB_MOD_NAME_CAPS` = bit 4 `0x10`) while preserving
    `(Shift = 1 | Ctrl = 2 | Alt = 4 | Logo = 8)` so CapsLock never disables navigation or Backspace. -/
@[inline] def maskKeyMods (mods : UInt32) : UInt32 :=
  mods &&& 0xF

/-- Horizontal whitespace predicate (`' '`, `'\t'`, NBSP `U+00A0`, Unicode spaces `U+2000..U+200A`,
    NNBSP `U+202F`, MMSP `U+205F`, and CJK ideographic space `U+3000`), excluding `'\n'`. -/
@[inline] def isHorizSpace (c : Char) : Bool :=
  let n := c.toNat
  c == ' ' || c == '\t' || n == 0x00A0 || (0x2000 ≤ n && n ≤ 0x200A) ||
    n == 0x202F || n == 0x205F || n == 0x3000

/-- Common non-ASCII Unicode punctuation (`«`, `»`, `·`, General Punctuation `U+2010..U+205E`,
    and CJK Symbols & Punctuation `U+3001..U+301F`) excluded from word tokens. -/
@[inline] def isUnicodePunct (c : Char) : Bool :=
  let n := c.toNat
  n == 0x00AB || n == 0x00BB || n == 0x00B7 ||
    (0x2010 ≤ n && n ≤ 0x2027) || (0x2030 ≤ n && n ≤ 0x205E) ||
    (0x3001 ≤ n && n ≤ 0x301F)

/-- Word character predicate shared across `ComposerBuffer`, `InlineRenameState`, and `CommandPalette`. -/
@[inline] def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || (c.toNat ≥ 0x80 && !isHorizSpace c && !isUnicodePunct c)

/-- Contiguous non-word, non-whitespace punctuation predicate (excluding `'\n'`). -/
@[inline] def isWordPunct (c : Char) : Bool :=
  !isWordChar c && !isHorizSpace c && c != '\n'

/-- Step backward across `chars[0..n)` while `pred` holds. -/
def stepBackWhile (chars : Array Char) (pred : Char → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if h : k < chars.size then
      if pred chars[k] then stepBackWhile chars pred k else k + 1
    else
      stepBackWhile chars pred k

/-- Previous word boundary before `rawCur` (`Ctrl/Alt+Left`, `Ctrl/Alt+Backspace`, `Ctrl+W`).
    Steps back over one `'\n'` when immediately after a line break; otherwise skips trailing
    horizontal whitespace on the current line and consumes one contiguous word or punctuation run. -/
def prevWordPos (chars : Array Char) (rawCur : Nat) : Nat :=
  let cur := min rawCur chars.size
  match cur with
  | 0 => 0
  | k + 1 =>
    if h : k < chars.size then
      let c := chars[k]
      if c == '\n' then k
      else
        let i := stepBackWhile chars isHorizSpace (k + 1)
        match i with
        | 0 => 0
        | j + 1 =>
          if hj : j < chars.size then
            let cj := chars[j]
            if cj == '\n' then j + 1
            else if isWordChar cj then stepBackWhile chars isWordChar (j + 1)
            else stepBackWhile chars isWordPunct (j + 1)
          else j + 1
    else 0

/-- Step forward across `chars[idx..size)` with explicit fuel `≤ chars.size - idx`. -/
def stepFwdWhileAux (chars : Array Char) (pred : Char → Bool) (idx : Nat) : Nat → Nat
  | 0 => min idx chars.size
  | fuel + 1 =>
    if h : idx < chars.size then
      if pred chars[idx] then stepFwdWhileAux chars pred (idx + 1) fuel else idx
    else chars.size

@[inline] def stepFwdWhile (chars : Array Char) (pred : Char → Bool) (idx : Nat) : Nat :=
  stepFwdWhileAux chars pred idx (chars.size - idx)

/-- Next word boundary after `rawCur` (`Ctrl/Alt+Right`, `Ctrl/Alt+Delete`). -/
def nextWordPos (chars : Array Char) (rawCur : Nat) : Nat :=
  let n := chars.size
  let cur := min rawCur n
  if h : cur < n then
    let c := chars[cur]
    if c == '\n' then cur + 1
    else
      let i := stepFwdWhile chars isHorizSpace cur
      if hi : i < n then
        let ci := chars[i]
        if ci == '\n' then i
        else if isWordChar ci then stepFwdWhile chars isWordChar i
        else stepFwdWhile chars isWordPunct i
      else n
  else n

/-- Minimum kinetic coast speed (`0.20` logical px/ms = `200` milli-px/ms) at which a primary
    clickpad tap acts as a scroll brake rather than clicking a moving link under the finger. -/
def kineticBrakeThresholdMilliPxPerMs : Nat := 200

/-- Decide whether a button-down during kinetic coasting captures a primary brake (`(true, false)`),
    forwards `POINTER_DOWN` immediately (`(false, true)`), or preserves `priorCaptured` on non-primary
    buttons (`(priorCaptured, true)` without leaking a phantom primary button bit). -/
@[inline] def stepKineticButtonDown (priorCaptured coasting : Bool) (speedMilliPxPerMs : Nat)
    (isPrimary : Bool) : Bool × Bool :=
  if isPrimary then
    if coasting && speedMilliPxPerMs ≥ kineticBrakeThresholdMilliPxPerMs then
      (true, false)
    else
      (false, true)
  else
    (priorCaptured, true)

/-- Promote a captured kinetic-brake press into a real `POINTER_DOWN` ONLY when spatial displacement
    exceeds the `2.3` dev-px clickpad deadzone (never on elapsed time alone). -/
@[inline] def stepKineticDragStart (brakeCaptured exceedsSpatialDeadzone : Bool) : Bool × Bool :=
  if brakeCaptured && exceedsSpatialDeadzone then (false, true) else (brakeCaptured, false)

/-- Resolve button-up after a potential kinetic brake: a non-dragged primary tap swallows `POINTER_UP`
    (`(false, false)`), preventing accidental link activation on `touchpad.tap_to_click = true`. -/
@[inline] def stepKineticButtonUp (brakeCaptured : Bool) (isPrimary : Bool) : Bool × Bool :=
  if brakeCaptured && isPrimary then (false, false) else (brakeCaptured, true)

/-! ## Extended Grapheme Cluster Segmentation (UAX #29 GB3–GB13 Conformance Oracle) -/

/-- Zero-Width Joiner (`U+200D`), joining emoji ZWJ sequences such as `👨‍👩‍👧‍👦`. -/
@[inline] def isZWJ (c : Char) : Bool :=
  c.toNat == 0x200D

/-- Regional Indicator symbols (`U+1F1E6..U+1F1FF`), paired two-by-two into flag graphemes (`🇫🇷`). -/
@[inline] def isRegionalIndicator (c : Char) : Bool :=
  let n := c.toNat
  0x1F1E6 ≤ n && n ≤ 0x1F1FF

/-- UAX #29 `Control` (`GCB = Control`, excluding `CR` `0x0D` and `LF` `0x0A` handled separately in GB3):
    C0/C1/DEL (`< 0x20`, `0x7F..0x9F`), Line/Paragraph Separator (`U+2028`, `U+2029`), and format/bidi
    default-ignorable controls (`U+00AD`, `U+061C`, `U+180E`, `U+200B`, `U+200E..U+200F`,
    `U+202A..U+202E`, `U+2060..U+206F`, `U+FEFF`, `U+FFF9..U+FFFB`). -/
@[inline] def isGraphemeControl (c : Char) : Bool :=
  let n := c.toNat
  n < 0x20 || (0x7F ≤ n && n ≤ 0x9F) || n == 0x00AD || n == 0x061C || n == 0x180E ||
  n == 0x200B || (0x200E ≤ n && n ≤ 0x200F) || (0x2028 ≤ n && n ≤ 0x202E) ||
  (0x2060 ≤ n && n ≤ 0x206F) || n == 0xFEFF || (0xFFF9 ≤ n && n ≤ 0xFFFB)

/-- UAX #29 `Prepend` (`GCB = Prepend`, GB9b: `Prepend ×` non-control): complete Unicode `Prepend`
    class including Arabic/Syriac/Kaithi subtending marks, Malayalam dot reph (`U+0D4E`), and Brahmic
    cluster-initial repha/jihvamuliya signs (`U+111C2..U+11F02`). -/
@[inline] def isGraphemePrepend (c : Char) : Bool :=
  let n := c.toNat
  (0x0600 ≤ n && n ≤ 0x0605) || n == 0x06DD || n == 0x070F ||
  (0x0890 ≤ n && n ≤ 0x0891) || n == 0x08E2 || n == 0x0D4E ||
  n == 0x110BD || n == 0x110CD || (0x111C2 ≤ n && n ≤ 0x111C3) ||
  n == 0x1193F || n == 0x11941 || n == 0x11A3A ||
  (0x11A84 ≤ n && n ≤ 0x11A89) || n == 0x11D46 || n == 0x11F02

/-- Hangul Jamo & precomposed syllable classes for UAX #29 GB6–GB8 (`L`, `V`, `T`, `LV`, `LVT`). -/
@[inline] def isHangulL (c : Char) : Bool :=
  let n := c.toNat
  (0x1100 ≤ n && n ≤ 0x115F) || (0xA960 ≤ n && n ≤ 0xA97C)

@[inline] def isHangulV (c : Char) : Bool :=
  let n := c.toNat
  (0x1160 ≤ n && n ≤ 0x11A7) || (0xD7B0 ≤ n && n ≤ 0xD7C6)

@[inline] def isHangulT (c : Char) : Bool :=
  let n := c.toNat
  (0x11A8 ≤ n && n ≤ 0x11FF) || (0xD7CB ≤ n && n ≤ 0xD7FB)

@[inline] def isHangulLV (c : Char) : Bool :=
  let n := c.toNat
  0xAC00 ≤ n && n ≤ 0xD7A3 && (n - 0xAC00) % 28 == 0

@[inline] def isHangulLVT (c : Char) : Bool :=
  let n := c.toNat
  0xAC00 ≤ n && n ≤ 0xD7A3 && (n - 0xAC00) % 28 != 0

@[inline] def isHangulPairJoined (prev curr : Char) : Bool :=
  (isHangulL prev && (isHangulL curr || isHangulV curr || isHangulLV curr || isHangulLVT curr)) ||
  ((isHangulLV prev || isHangulV prev) && (isHangulV curr || isHangulT curr)) ||
  ((isHangulLVT prev || isHangulT prev) && isHangulT curr)

/-- UAX #29 `Extend` and `SpacingMark` scalars (GB9 & GB9a): combining diacritics, European/Semitic/Indic/
    Southeast-Asian/Mongolian/CJK marks & dependent vowel signs (explicitly excluding `Lo` Avagraha letters
    such as `U+093D` `'ऽ'`), ZWNJ (`U+200C`), keycap (`U+20D0..U+20FF`), variation selectors, skin-tone
    modifiers (`U+1F3FB..U+1F3FF`), and emoji tag sequences (`U+E0020..U+E007F`). -/
@[inline] def isGraphemeExtend (c : Char) : Bool :=
  let n := c.toNat
  (0x0300 ≤ n && n ≤ 0x036F) ||
  (0x0483 ≤ n && n ≤ 0x0489) ||
  (0x0591 ≤ n && n ≤ 0x05BD) || n == 0x05BF || n == 0x05C1 || n == 0x05C2 ||
  n == 0x05C4 || n == 0x05C5 || n == 0x05C7 ||
  (0x0610 ≤ n && n ≤ 0x061A) || (0x064B ≤ n && n ≤ 0x065F) || n == 0x0670 ||
  (0x06D6 ≤ n && n ≤ 0x06DC) || (0x06DF ≤ n && n ≤ 0x06E4) || n == 0x06E7 || n == 0x06E8 ||
  (0x06EA ≤ n && n ≤ 0x06ED) || n == 0x0711 || (0x0730 ≤ n && n ≤ 0x074A) ||
  (0x07A6 ≤ n && n ≤ 0x07B0) || (0x07EB ≤ n && n ≤ 0x07F3) || n == 0x07FD ||
  (0x0816 ≤ n && n ≤ 0x0819) || (0x081B ≤ n && n ≤ 0x0823) || (0x0825 ≤ n && n ≤ 0x0827) ||
  (0x0829 ≤ n && n ≤ 0x082D) || (0x0859 ≤ n && n ≤ 0x085B) || (0x0897 ≤ n && n ≤ 0x089F) ||
  (0x08CA ≤ n && n ≤ 0x08E1) || (0x08E3 ≤ n && n ≤ 0x0903) ||
  (0x093A ≤ n && n ≤ 0x093C) || (0x093E ≤ n && n ≤ 0x094F) ||
  (0x0951 ≤ n && n ≤ 0x0957) || (0x0962 ≤ n && n ≤ 0x0963) ||
  (0x0981 ≤ n && n ≤ 0x0983) || n == 0x09BC || (0x09BE ≤ n && n ≤ 0x09C4) ||
  (0x09C7 ≤ n && n ≤ 0x09C8) || (0x09CB ≤ n && n ≤ 0x09CE) || n == 0x09D7 || (0x09E2 ≤ n && n ≤ 0x09E3) ||
  (0x0A01 ≤ n && n ≤ 0x0A03) || n == 0x0A3C || (0x0A3E ≤ n && n ≤ 0x0A42) ||
  (0x0A47 ≤ n && n ≤ 0x0A48) || (0x0A4B ≤ n && n ≤ 0x0A4D) || n == 0x0A51 ||
  (0x0A70 ≤ n && n ≤ 0x0A71) || n == 0x0A75 ||
  (0x0A81 ≤ n && n ≤ 0x0A83) || n == 0x0ABC || (0x0ABE ≤ n && n ≤ 0x0AC5) ||
  (0x0AC7 ≤ n && n ≤ 0x0AC9) || (0x0ACB ≤ n && n ≤ 0x0ACD) || (0x0AE2 ≤ n && n ≤ 0x0AE3) ||
  (0x0AFA ≤ n && n ≤ 0x0AFF) ||
  (0x0B01 ≤ n && n ≤ 0x0B03) || n == 0x0B3C || (0x0B3E ≤ n && n ≤ 0x0B44) ||
  (0x0B47 ≤ n && n ≤ 0x0B48) || (0x0B4B ≤ n && n ≤ 0x0B4D) || (0x0B55 ≤ n && n ≤ 0x0B57) ||
  (0x0B62 ≤ n && n ≤ 0x0B63) ||
  n == 0x0B82 || (0x0BBE ≤ n && n ≤ 0x0BC2) || (0x0BC6 ≤ n && n ≤ 0x0BC8) ||
  (0x0BCA ≤ n && n ≤ 0x0BCD) || n == 0x0BD7 ||
  (0x0C00 ≤ n && n ≤ 0x0C04) || n == 0x0C3C || (0x0C3E ≤ n && n ≤ 0x0C44) ||
  (0x0C46 ≤ n && n ≤ 0x0C48) || (0x0C4A ≤ n && n ≤ 0x0C4D) || (0x0C55 ≤ n && n ≤ 0x0C56) ||
  (0x0C62 ≤ n && n ≤ 0x0C63) ||
  (0x0C81 ≤ n && n ≤ 0x0C83) || n == 0x0CBC || (0x0CBE ≤ n && n ≤ 0x0CC4) ||
  (0x0CC6 ≤ n && n ≤ 0x0CC8) || (0x0CCA ≤ n && n ≤ 0x0CCD) || (0x0CD5 ≤ n && n ≤ 0x0CD6) ||
  (0x0CE2 ≤ n && n ≤ 0x0CE3) ||
  (0x0D00 ≤ n && n ≤ 0x0D03) || (0x0D3B ≤ n && n ≤ 0x0D3C) || (0x0D3E ≤ n && n ≤ 0x0D44) ||
  (0x0D46 ≤ n && n ≤ 0x0D48) || (0x0D4A ≤ n && n ≤ 0x0D4D) || n == 0x0D57 || (0x0D62 ≤ n && n ≤ 0x0D63) ||
  (0x0D81 ≤ n && n ≤ 0x0D83) || n == 0x0DCA || (0x0DCF ≤ n && n ≤ 0x0DD4) || n == 0x0DD6 ||
  (0x0DD8 ≤ n && n ≤ 0x0DDF) || (0x0DF2 ≤ n && n ≤ 0x0DF3) ||
  n == 0x0E31 || (0x0E33 ≤ n && n ≤ 0x0E3A) || (0x0E47 ≤ n && n ≤ 0x0E4E) ||
  n == 0x0EB1 || (0x0EB3 ≤ n && n ≤ 0x0EBC) || (0x0EC8 ≤ n && n ≤ 0x0ECD) ||
  (0x0F18 ≤ n && n ≤ 0x0F19) || n == 0x0F35 || n == 0x0F37 || n == 0x0F39 ||
  (0x0F3E ≤ n && n ≤ 0x0F3F) || (0x0F71 ≤ n && n ≤ 0x0F84) || (0x0F86 ≤ n && n ≤ 0x0F87) ||
  (0x0F8D ≤ n && n ≤ 0x0F97) || (0x0F99 ≤ n && n ≤ 0x0FBC) || n == 0x0FC6 ||
  (0x102B ≤ n && n ≤ 0x103E) || (0x1056 ≤ n && n ≤ 0x1059) || (0x105E ≤ n && n ≤ 0x1060) ||
  (0x1062 ≤ n && n ≤ 0x1064) || (0x1067 ≤ n && n ≤ 0x106D) || (0x1071 ≤ n && n ≤ 0x1074) ||
  (0x1082 ≤ n && n ≤ 0x108D) || n == 0x108F || (0x109A ≤ n && n ≤ 0x109D) ||
  (0x17B4 ≤ n && n ≤ 0x17D3) || n == 0x17DD ||
  (0x180B ≤ n && n ≤ 0x180D) || n == 0x180F || (0x1885 ≤ n && n ≤ 0x1886) || n == 0x18A9 ||
  (0x1AB0 ≤ n && n ≤ 0x1AFF) || (0x1DC0 ≤ n && n ≤ 0x1DFF) ||
  n == 0x200C || (0x20D0 ≤ n && n ≤ 0x20FF) ||
  (0x302A ≤ n && n ≤ 0x302F) || (0x3099 ≤ n && n ≤ 0x309A) ||
  (0xFE00 ≤ n && n ≤ 0xFE0F) || (0xFE20 ≤ n && n ≤ 0xFE2F) || (0xFF9E ≤ n && n ≤ 0xFF9F) ||
  (0x1F3FB ≤ n && n ≤ 0x1F3FF) ||
  (0xE0020 ≤ n && n ≤ 0xE007F) || (0xE0100 ≤ n && n ≤ 0xE01EF)

/-- UAX #29 `InCB = Linker` virama scalars for Indic conjunct clusters (`GB9c`, e.g. `"क्ष"`). -/
@[inline] def isIndicLinker (c : Char) : Bool :=
  let n := c.toNat
  n == 0x094D || n == 0x09CD || n == 0x0A4D || n == 0x0ACD || n == 0x0B4D ||
  n == 0x0BCD || n == 0x0C4D || n == 0x0CCD || n == 0x0D4D || n == 0x0DCA ||
  n == 0x1039 || n == 0x17D2

/-- UAX #29 `InCB = Consonant` scalars for Indic conjunct clusters (`GB9c`). -/
@[inline] def isIndicConsonant (c : Char) : Bool :=
  let n := c.toNat
  (0x0915 ≤ n && n ≤ 0x0939) || (0x0958 ≤ n && n ≤ 0x095F) || (0x0978 ≤ n && n ≤ 0x097F) ||
  (0x0995 ≤ n && n ≤ 0x09B9) || (0x09DC ≤ n && n ≤ 0x09DF) || (0x09F0 ≤ n && n ≤ 0x09F1) ||
  (0x0A15 ≤ n && n ≤ 0x0A39) || (0x0A59 ≤ n && n ≤ 0x0A5E) ||
  (0x0A95 ≤ n && n ≤ 0x0AB9) || n == 0x0AF9 ||
  (0x0B15 ≤ n && n ≤ 0x0B39) || (0x0B5C ≤ n && n ≤ 0x0B5D) || n == 0x0B5F || n == 0x0B71 ||
  (0x0B95 ≤ n && n ≤ 0x0BB9) ||
  (0x0C15 ≤ n && n ≤ 0x0C39) || (0x0C58 ≤ n && n ≤ 0x0C5A) ||
  (0x0C95 ≤ n && n ≤ 0x0CB9) || n == 0x0CDE ||
  (0x0D15 ≤ n && n ≤ 0x0D3A) ||
  (0x0D9A ≤ n && n ≤ 0x0DC6) ||
  (0x1000 ≤ n && n ≤ 0x102A) || n == 0x103F || (0x1050 ≤ n && n ≤ 0x1055) ||
  (0x1780 ≤ n && n ≤ 0x17A2)

/-- Scan backward before an Indic consonant (`GB9c`): matches `InCB=Consonant [Extend|ZWJ|Linker]* Linker [Extend|ZWJ|Linker]*`. -/
def hasPrecedingIndicConjunct (chars : Array Char) (seenLinker : Bool) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < chars.size then
      let c := chars[k]
      if isIndicLinker c then hasPrecedingIndicConjunct chars true k
      else if isZWJ c || isGraphemeExtend c then hasPrecedingIndicConjunct chars seenLinker k
      else seenLinker && isIndicConsonant c
    else false

/-- `Extended_Pictographic` emoji scalars eligible to join across `ZWJ` under UAX #29 GB11
    (explicitly excluding `Regional_Indicator` `U+1F1E6..U+1F1FF` and non-pictographic enclosed letters
    so `"🇦\u200D😀"` segments into `[0, 2, 3]` matching ICU 78). -/
@[inline] def isExtendedPictographic (c : Char) : Bool :=
  let n := c.toNat
  !isRegionalIndicator c &&
  ((n == 0x1F004 || n == 0x1F0CF || n == 0x1F170 || n == 0x1F171 || n == 0x1F17E ||
    n == 0x1F17F || n == 0x1F18E || (0x1F191 ≤ n && n ≤ 0x1F19A) ||
    (0x1F201 ≤ n && n ≤ 0x1FAFF)) ||
   (0x2600 ≤ n && n ≤ 0x27BF) ||
   (0x2300 ≤ n && n ≤ 0x23FF) ||
   (0x2B05 ≤ n && n ≤ 0x2B55) ||
   (0x2194 ≤ n && n ≤ 0x21AA) ||
   (0x25AA ≤ n && n ≤ 0x25FE) ||
   n == 0x00A9 || n == 0x00AE || n == 0x203C || n == 0x2049 ||
   n == 0x2122 || n == 0x2139 || n == 0x2934 || n == 0x2935 ||
   n == 0x3030 || n == 0x303D || n == 0x3297 || n == 0x3299)

/-- Scan backward before a `ZWJ` at `zwjIdx`, skipping `Extend*`, to verify a leading `Extended_Pictographic` (GB11). -/
def hasPrecedingPictographic (chars : Array Char) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < chars.size then
      let c := chars[k]
      if isGraphemeExtend c then hasPrecedingPictographic chars k
      else isExtendedPictographic c
    else false

/-- Count consecutive `Regional_Indicator` scalars immediately preceding `idx` (GB12/GB13). -/
def countPrecedingRI (chars : Array Char) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if h : k < chars.size then
      if isRegionalIndicator chars[k] then 1 + countPrecedingRI chars k else 0
    else 0

/-- UAX #29 extended-grapheme boundary oracle (GB3–GB13) at scalar offset `idx` in `chars`:
    - `0` and `chars.size` (and out-of-range offsets) are always boundaries (GB1/GB2).
    - Never breaks `CR × LF` (GB3); always breaks around controls/line-separators (GB4/GB5).
    - Joins Hangul Jamo & precomposed syllables `L`/`V`/`T`/`LV`/`LVT` (GB6–GB8).
    - Never breaks before `Extend` / `ZWJ` / `SpacingMark` (GB9/GB9a) or after `Prepend` (GB9b).
    - Joins Indic `Consonant + Virama + Consonant` conjuncts (GB9c).
    - Never breaks `Extended_Pictographic Extend* ZWJ × Extended_Pictographic` (GB11).
    - Pairs `Regional_Indicator` flags two-by-two (GB12/GB13).
    - Breaks between distinct ASCII/symbol graphemes (preserving `"->"` ligature stops). -/
def isGraphemeBoundaryAt (chars : Array Char) (idx : Nat) : Bool :=
  if idx == 0 || idx ≥ chars.size then true
  else
    let prev := chars[idx - 1]!
    let curr := chars[idx]!
    if prev == '\r' && curr == '\n' then false
    else if prev.toNat < 0x80 && curr.toNat < 0x80 then true
    else if isGraphemeControl prev || isGraphemeControl curr then true
    else if isHangulPairJoined prev curr then false
    else if isGraphemeExtend curr || isZWJ curr then false
    else if isGraphemePrepend prev then false
    else if isIndicConsonant curr && hasPrecedingIndicConjunct chars false idx then false
    else if isZWJ prev && isExtendedPictographic curr && hasPrecedingPictographic chars (idx - 1) then false
    else if isRegionalIndicator prev && isRegionalIndicator curr && (countPrecedingRI chars idx) % 2 == 1 then false
    else true

/-- Structural backward scan to the greatest extended-grapheme boundary `< k` (reaching `0` at base). -/
def prevGraphemePosAux (chars : Array Char) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if isGraphemeBoundaryAt chars k then k
    else prevGraphemePosAux chars k

/-- Greatest extended-grapheme boundary strictly before `min rawCur chars.size` (or `0` at `0`). -/
@[inline] def prevGraphemePos (chars : Array Char) (rawCur : Nat) : Nat :=
  let cur := min rawCur chars.size
  match cur with
  | 0 => 0
  | k + 1 => prevGraphemePosAux chars (k + 1)

/-- Structural forward scan to the least extended-grapheme boundary `≥ idx` (reaching `chars.size` at base). -/
def nextGraphemePosAux (chars : Array Char) (idx : Nat) : Nat → Nat
  | 0 => chars.size
  | fuel + 1 =>
    if idx ≥ chars.size then chars.size
    else if isGraphemeBoundaryAt chars idx then idx
    else nextGraphemePosAux chars (idx + 1) fuel

/-- Least extended-grapheme boundary strictly after `min rawCur chars.size` (or `chars.size` at end). -/
@[inline] def nextGraphemePos (chars : Array Char) (rawCur : Nat) : Nat :=
  let n := chars.size
  let cur := min rawCur n
  if cur < n then nextGraphemePosAux chars (cur + 1) (n - (cur + 1))
  else n

/-- Snap a scalar offset `pos` down to the start of its enclosing extended grapheme cluster. -/
@[inline] def snapToGraphemeStart (chars : Array Char) (pos : Nat) : Nat :=
  let p := min pos chars.size
  if isGraphemeBoundaryAt chars p then p else prevGraphemePos chars p

/-- Snap a scalar offset `pos` up to the end of its enclosing extended grapheme cluster. -/
@[inline] def snapToGraphemeEnd (chars : Array Char) (pos : Nat) : Nat :=
  let p := min pos chars.size
  if isGraphemeBoundaryAt chars p then p else nextGraphemePos chars p

/-- Grapheme-aligned previous word boundary (`Muse-M1` cure: never lands between a base symbol and its
    combining mark, e.g. `"-\u0301a"` from `3` lands at `0` rather than `1`). -/
@[inline] def prevWordGraphemePos (chars : Array Char) (rawCur : Nat) : Nat :=
  snapToGraphemeStart chars (prevWordPos chars rawCur)

/-- Grapheme-aligned next word boundary (`Muse-M1` cure: `"-\u0301a"` from `0` lands at `3` rather than `1`). -/
@[inline] def nextWordGraphemePos (chars : Array Char) (rawCur : Nat) : Nat :=
  snapToGraphemeEnd chars (nextWordPos chars rawCur)

/-- Structural scan collecting extended-grapheme boundaries strictly inside `(s0, s1)`. -/
def ligatureInnerStopsAux (chars : Array Char) (idx : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 =>
    if isGraphemeBoundaryAt chars idx then idx :: ligatureInnerStopsAux chars (idx + 1) rem
    else ligatureInnerStopsAux chars (idx + 1) rem

/-- Interior extended-grapheme-boundary scalar offsets strictly inside `(s0, s1)`:
    non-empty ONLY for multi-grapheme ligatures (`"->"` -> `[1]`), empty (`[]`) for single
    extended graphemes (`"e\u0301"`, `"👨‍👩‍👧‍👦"`). -/
@[inline] def ligatureInnerStops (chars : Array Char) (s0 s1 : Nat) : List Nat :=
  let hi := min s1 chars.size
  if hi ≤ s0 + 1 then []
  else ligatureInnerStopsAux chars (s0 + 1) (hi - (s0 + 1))

/-! ## Wayland `wl_seat.capabilities` pointer & keyboard hotplug decision kernel (`W8-5`) -/

/-- Pure action plan for a Wayland `wl_seat.capabilities` hotplug event (`W8-5`). -/
structure SeatCapabilityPlan where
  acquirePointer : Bool := false
  releasePointer : Bool := false
  emitPointerLeave : Bool := false
  acquireKeyboard : Bool := false
  releaseKeyboard : Bool := false
  emitClearPreedit : Bool := false
  emitResetModifiers : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Compute the exact `wl_seat.capabilities` (`WL_SEAT_CAPABILITY_POINTER = 1`,
`WL_SEAT_CAPABILITY_KEYBOARD = 2`) hotplug action plan from bound proxy presence
(`hasPointer`, `hasKeyboard`), hover state (`hasPointerEnter`), and compose preedit state
(`wasComposing`). Releasing stale proxies when capability bits drop to `0` ensures subsequent
device reconnects (`caps` bit restored to `1`) re-acquire fresh `wl_pointer` / `wl_keyboard`
objects instead of remaining permanently deaf on dead proxies (`W8-5`). -/
@[inline] def planSeatCapabilities (caps : UInt32)
    (hasPointer hasKeyboard hasPointerEnter wasComposing : Bool) : SeatCapabilityPlan :=
  let wantPtr := (caps &&& 1) != 0
  let wantKbd := (caps &&& 2) != 0
  let relPtr := !wantPtr && hasPointer
  let relKbd := !wantKbd && hasKeyboard
  { acquirePointer := wantPtr && !hasPointer
    releasePointer := relPtr
    emitPointerLeave := relPtr && hasPointerEnter
    acquireKeyboard := wantKbd && !hasKeyboard
    releaseKeyboard := relKbd
    emitClearPreedit := relKbd && wasComposing
    emitResetModifiers := relKbd }

/-! ## Wayland `wl_keyboard.enter` held-keys decoder & evdev fallback keysym map (`W9-2`) -/

/-- Map common Linux evdev modifier keycodes to XKB keysyms when XKB state is unavailable (`W9-2`). -/
@[inline] def fallbackEvdevKeysym (key : UInt32) : UInt32 :=
  if key == 42 then 0xffe1 else if key == 54 then 0xffe2
  else if key == 29 then 0xffe3 else if key == 97 then 0xffe4
  else if key == 56 then 0xffe9 else if key == 100 then 0xffea
  else if key == 125 then 0xffeb else if key == 126 then 0xffec
  else key

/-- Structural decoder for Wayland `wl_keyboard.enter`'s `wl_array` of little-endian `uint32_t` keycodes (`W9-2`). -/
def decodeEnterKeycodesAux (bytes : ByteArray) (off rem : Nat) : List UInt32 :=
  match rem with
  | 0 => []
  | rem' + 1 =>
    if off + 4 ≤ bytes.size then
      let b0 := (bytes.get! off).toUInt32
      let b1 := (bytes.get! (off + 1)).toUInt32 <<< 8
      let b2 := (bytes.get! (off + 2)).toUInt32 <<< 16
      let b3 := (bytes.get! (off + 3)).toUInt32 <<< 24
      (b0 ||| b1 ||| b2 ||| b3) :: decodeEnterKeycodesAux bytes (off + 4) rem'
    else []

/-- Decode all complete 4-byte little-endian evdev keycodes from a `wl_keyboard.enter` `keys` array (`W9-2`). -/
@[inline] def decodeEnterKeycodes (bytes : ByteArray) : List UInt32 :=
  decodeEnterKeycodesAux bytes 0 (bytes.size / 4)

/-! ## IME preedit caret (`ImeCaret`, upstreamed from OrbDesktop PR #2843) -/

/-- Shared IME composition caret: a UTF-8 scalar offset into the preedit, or a hidden caret. -/
structure ImeCaret where
  scalar : Option Nat := none
  hidden : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Hide the caret when a non-empty preedit reports both cursor bounds negative. -/
@[inline] def ImeCaret.shouldHide (text : String) (cb ce : Int) : Bool :=
  !text.isEmpty && cb < 0 && ce < 0

/-- Count complete UTF-8 scalars in `chars` covered by the first `bytes` of UTF-8. -/
def ImeCaret.countUtf8Scalars (bytes : Nat) : List Char → Nat
  | [] => 0
  | c :: rest =>
    let sz := c.utf8Size
    if bytes < sz then 0
    else if bytes == sz then 1
    else 1 + ImeCaret.countUtf8Scalars (bytes - sz) rest

/-- Map Wayland `cursor_begin` / `cursor_end` byte offsets onto an `ImeCaret`. -/
def ImeCaret.fromBytes (text : String) (cursorBegin cursorEnd : Int) : ImeCaret :=
  if text.isEmpty then {}
  else if ImeCaret.shouldHide text cursorBegin cursorEnd then { hidden := true }
  else
    let byteOff := (if cursorBegin < 0 then cursorEnd else cursorBegin).toNat
    { scalar := some (ImeCaret.countUtf8Scalars byteOff text.toList) }

/-- Alias of `ImeCaret.fromBytes`. -/
@[inline] def ImeCaret.fromUtf8Bytes := ImeCaret.fromBytes

/-- Scalar offset of `caret` into `text`, clamped to `text.length`. -/
@[inline] def ImeCaret.offset (caret : ImeCaret) (text : String) : Nat :=
  min text.length (caret.scalar.getD text.length)

/-- Split `text` into the prefix before the IME caret and the suffix after it. -/
def ImeCaret.splitPreedit (caret : ImeCaret) (text : String) : String × String :=
  let off := caret.offset text
  (String.ofList (text.toList.take off), String.ofList (text.toList.drop off))

/-- Normalize raw Wayland `preedit_string` AND map raw UTF-8 `(cursorBegin, cursorEnd)` byte offsets
through `normalize` so CRLF/Tab/C0 normalizations never shift the interior IME caret (`Orb #2843`). -/
def ImeCaret.fromRawPreedit (normalize : String → String) (raw : String)
    (cursorBegin cursorEnd : Int) : String × ImeCaret :=
  let norm := normalize raw
  if norm.isEmpty then ("", {})
  else
    let rawCaret := ImeCaret.fromBytes raw cursorBegin cursorEnd
    if rawCaret.hidden then (norm, { hidden := true })
    else
      match rawCaret.scalar with
      | none => (norm, {})
      | some rawOff =>
        let normPref := normalize (String.ofList (raw.toList.take rawOff))
        (norm, { scalar := some (min norm.length normPref.length) })

end LeanUI
