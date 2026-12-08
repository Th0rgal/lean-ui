import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.V2Defs
/-!
# LeanUI.Style — declarative style, theme, and palette tokens (`0` FFI)
-/
namespace LeanUI

/-- Logical coordinate or dimension in 1/64 logical pixel (`subPerPx = 64`). -/
abbrev SubPx := Nat

/-- Convert whole logical pixels to `SubPx` (`1/64` px units). -/
@[inline] def pxToSub (px : Nat) : SubPx := px * subPerPx

/-- Scale a `SubPx` length by Wayland fractional `scale120` into device pixels (rounded to nearest). -/
@[inline] def scaleSubPx (scale120 : Nat) (v : SubPx) : Nat :=
  (roundDev scale120 (Int.ofNat v)).toNat

/-- Four-sided edge insets (top, right, bottom, left) in `SubPx`. -/
structure Edges where
  top : SubPx := 0
  right : SubPx := 0
  bottom : SubPx := 0
  left : SubPx := 0
  deriving DecidableEq, Repr, Inhabited

namespace Edges

@[inline] def zero : Edges := {}

@[inline] def all (v : SubPx) : Edges :=
  { top := v, right := v, bottom := v, left := v }

@[inline] def xy (x y : SubPx) : Edges :=
  { top := y, right := x, bottom := y, left := x }

@[inline] def trbl (t r b l : SubPx) : Edges :=
  { top := t, right := r, bottom := b, left := l }

@[inline] def horizontal (e : Edges) : SubPx := e.left + e.right

@[inline] def vertical (e : Edges) : SubPx := e.top + e.bottom

@[inline] def mainSum (axis : Axis) (e : Edges) : SubPx :=
  match axis with
  | .row => e.horizontal
  | .column => e.vertical

@[inline] def crossSum (axis : Axis) (e : Edges) : SubPx :=
  match axis with
  | .row => e.vertical
  | .column => e.horizontal

@[inline] def mainStart (axis : Axis) (e : Edges) : SubPx :=
  match axis with
  | .row => e.left
  | .column => e.top

@[inline] def crossStart (axis : Axis) (e : Edges) : SubPx :=
  match axis with
  | .row => e.top
  | .column => e.left

end Edges

/-- Per-corner radii (top-left, top-right, bottom-right, bottom-left) in `SubPx`. -/
structure CornerRadii where
  topLeft : SubPx := 0
  topRight : SubPx := 0
  bottomRight : SubPx := 0
  bottomLeft : SubPx := 0
  deriving DecidableEq, Repr, Inhabited

namespace CornerRadii

@[inline] def zero : CornerRadii := {}

@[inline] def uniform (r : SubPx) : CornerRadii :=
  { topLeft := r, topRight := r, bottomRight := r, bottomLeft := r }

@[inline] def isZero (c : CornerRadii) : Bool :=
  c.topLeft == 0 && c.topRight == 0 && c.bottomRight == 0 && c.bottomLeft == 0

@[inline] def isUniform (c : CornerRadii) : Bool :=
  c.topLeft == c.topRight && c.topRight == c.bottomRight && c.bottomRight == c.bottomLeft

@[inline] def toDevTuple (scale120 : Nat) (c : CornerRadii) : Nat × Nat × Nat × Nat :=
  (scaleSubPx scale120 c.topLeft,
   scaleSubPx scale120 c.topRight,
   scaleSubPx scale120 c.bottomRight,
   scaleSubPx scale120 c.bottomLeft)

end CornerRadii

/-- Per-side border widths and stroke color. -/
structure BorderStyle where
  widths : Edges := {}
  color : Color := 0x00000000
  deriving DecidableEq, Repr, Inhabited

namespace BorderStyle

@[inline] def none : BorderStyle := {}

@[inline] def uniform (width : SubPx) (color : Color) : BorderStyle :=
  { widths := Edges.all width, color := color }

@[inline] def isVisible (b : BorderStyle) : Bool :=
  (b.widths.top > 0 || b.widths.right > 0 || b.widths.bottom > 0 || b.widths.left > 0) &&
    (b.color &&& 0x000000FF) != 0

@[inline] def isUniform (b : BorderStyle) : Bool :=
  b.widths.top == b.widths.right &&
    b.widths.right == b.widths.bottom &&
    b.widths.bottom == b.widths.left

@[inline] def toDevTuple (scale120 : Nat) (b : BorderStyle) : Nat × Nat × Nat × Nat :=
  (scaleSubPx scale120 b.widths.top,
   scaleSubPx scale120 b.widths.right,
   scaleSubPx scale120 b.widths.bottom,
   scaleSubPx scale120 b.widths.left)

end BorderStyle

/-- SDF drop shadow configuration in `SubPx`. -/
structure ShadowStyle where
  offsetX : Int := 0
  offsetY : Int := 0
  blur : SubPx := 0
  spread : Int := 0
  color : Color := 0x00000000
  deriving DecidableEq, Repr, Inhabited

namespace ShadowStyle

@[inline] def none : ShadowStyle := {}

@[inline] def isVisible (s : ShadowStyle) : Bool :=
  (s.color &&& 0x000000FF) != 0 && (s.blur > 0 || s.spread != 0 || s.offsetX != 0 || s.offsetY != 0)

end ShadowStyle

/-- Main-axis justification modes for Flexbox containers. -/
inductive Justify where
  | start
  | center
  | end_
  | spaceBetween
  deriving DecidableEq, Repr, Inhabited

/-! ## Cross-axis alignment and axis helpers -/

namespace Align

/-- Alias for `Align.«end»`. -/
@[inline] def end_ : Align := Align.«end»

end Align

namespace Axis

/-- Alias for `Axis.column`. -/
@[inline] def col : Axis := Axis.column

end Axis

/-- Which face a run uses: chrome, editorial prose, mono/telemetry, or icon glyphs. -/
inductive FontRole where
  | uiChrome
  | editorialProse
  | monoCode
  | iconGlyph
  deriving DecidableEq, Repr, Inhabited

/-- Typography style (sizes and metrics in `SubPx` `1/64` px units). -/
structure TextStyle where
  fontId : Nat := 0
  sizeSub : SubPx := 14 * subPerPx
  lineHeightSub : SubPx := 20 * subPerPx
  weight : Nat := 400
  color : Color := 0xECEFF4FF
  monospace : Bool := false
  italic : Bool := false
  underline : Bool := false
  /-- Face role. Defaults to UI chrome so existing constructors stay valid. -/
  role : FontRole := .uiChrome
  /-- OpenType `tnum`. On for telemetry and `Theme.codeText`. -/
  tabularNums : Bool := false
  /-- OpenType `calt,liga`. On by default. -/
  ligatures : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Declarative box layout & paint style. -/
structure BoxStyle where
  axis : Axis := .row
  align : Align := .start
  justify : Justify := .start
  padding : Edges := {}
  margin : Edges := {}
  gap : SubPx := 0
  basis : SubPx := 0
  grow : Nat := 0
  shrink : Nat := 1
  minWidth : SubPx := 0
  maxWidth : SubPx := 1048576 * subPerPx
  minHeight : SubPx := 0
  maxHeight : SubPx := 1048576 * subPerPx
  background : Color := 0x00000000
  radii : CornerRadii := {}
  border : BorderStyle := {}
  shadow : ShadowStyle := {}
  opacity : Nat := 255
  clip : Bool := false
  clipRounded : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace BoxStyle

@[inline] def row (gap : SubPx := 0) : BoxStyle :=
  { axis := .row, gap := gap }

@[inline] def col (gap : SubPx := 0) : BoxStyle :=
  { axis := .column, gap := gap }

@[inline] def withPadding (s : BoxStyle) (p : Edges) : BoxStyle :=
  { s with padding := p }

@[inline] def withMargin (s : BoxStyle) (m : Edges) : BoxStyle :=
  { s with margin := m }

@[inline] def withAlign (s : BoxStyle) (a : Align) : BoxStyle :=
  { s with align := a }

@[inline] def withJustify (s : BoxStyle) (j : Justify) : BoxStyle :=
  { s with justify := j }

@[inline] def withFlex (s : BoxStyle) (basis : SubPx) (grow : Nat := 0) (shrink : Nat := 1) : BoxStyle :=
  { s with basis := basis, grow := grow, shrink := shrink }

@[inline] def withFixedSize (s : BoxStyle) (w h : SubPx) : BoxStyle :=
  { s with minWidth := w, maxWidth := w, minHeight := h, maxHeight := h, basis := w, grow := 0, shrink := 0 }

@[inline] def withBg (s : BoxStyle) (c : Color) : BoxStyle :=
  { s with background := c }

@[inline] def withRadius (s : BoxStyle) (r : SubPx) : BoxStyle :=
  { s with radii := CornerRadii.uniform r }

@[inline] def withBorder (s : BoxStyle) (width : SubPx) (c : Color) : BoxStyle :=
  { s with border := BorderStyle.uniform width c }

@[inline] def withShadow (s : BoxStyle) (sh : ShadowStyle) : BoxStyle :=
  { s with shadow := sh }

end BoxStyle

/-- Complete semantic color palette (`0xRRGGBBAA`) for Orb Desktop parity. -/
structure Palette where
  canvas : Color
  surface : Color
  elevatedSurface : Color
  sidebar : Color
  header : Color
  border : Color
  borderSubtle : Color
  focusRing : Color
  textPrimary : Color
  textSecondary : Color
  textMuted : Color
  accent : Color
  accentMuted : Color
  codeBg : Color
  diffAddBg : Color
  diffAddText : Color
  diffDelBg : Color
  diffDelText : Color
  diffHunkBg : Color
  diffHunkText : Color
  danger : Color
  warning : Color
  success : Color
  shadowColor : Color
  /-- Selected sidebar row: `--bg-active` of `.sidebar` composited over `sidebar`. -/
  rowActive : Color
  /-- `--fg-strong`: label of the selected row. -/
  textStrong : Color
  /-- `--fg-4`: shortcut hints. -/
  textFaint : Color
  /-- `--stroke-strong`: composer border while it has focus. -/
  borderStrong : Color
  /-- `--plus-bg`, `--send-bg`, `--send-fg`: the round composer buttons. -/
  plusBg : Color
  sendBg : Color
  sendFg : Color
  deriving DecidableEq, Repr, Inhabited

/-- Typography scale in `SubPx` (`1/64` logical pixel units). -/
structure TypographyScale where
  xs : SubPx := 11 * subPerPx
  sm : SubPx := 12 * subPerPx
  base : SubPx := 14 * subPerPx
  md : SubPx := 15 * subPerPx
  lg : SubPx := 18 * subPerPx
  xl : SubPx := 22 * subPerPx
  xxl : SubPx := 28 * subPerPx
  lineTight : SubPx := 16 * subPerPx
  lineBase : SubPx := 20 * subPerPx
  lineRelaxed : SubPx := 24 * subPerPx
  lineHeading : SubPx := 32 * subPerPx
  fontSans : Nat := 0
  fontMono : Nat := 1
  /-- UI / menus / app chrome. Desktop primary is IBM Plex Sans. -/
  uiFamily : String := "IBM Plex Sans"
  /-- Long-form prose. Desktop primary is Michelangelus. -/
  editorialFamily : String := "Michelangelus"
  /-- Code and telemetry. `Lilex` with `tnum` when `TextStyle.tabularNums`. -/
  monoFamily : String := "Lilex"
  /-- Desktop icon face. -/
  iconFamily : String := "Font Awesome 7 Free"
  deriving DecidableEq, Repr, Inhabited

/-- Complete UI theme combining semantic palette, typography scale, and standard radii/borders. -/
structure Theme where
  isDark : Bool
  palette : Palette
  typo : TypographyScale := {}
  radiusSm : SubPx := 4 * subPerPx
  radiusMd : SubPx := 6 * subPerPx
  radiusLg : SubPx := 10 * subPerPx
  borderWidth : SubPx := 1 * subPerPx
  /-- Quiet `1px` `--focus-border` with zero outer halo. -/
  focusChrome : LeanUI.V2.FocusChrome := LeanUI.V2.quietFocusChrome
  deriving DecidableEq, Repr, Inhabited

/-- Obsidian app-chrome palette (`0xRRGGBBAA`). `bg` `#141414`, `surface` `#181818`,
`surfaceHover` `#1E1E1E`, `1px` border `#262626`. State accents only. -/
def orbDarkPalette : Palette := {
  canvas          := 0x141414FF
  surface         := 0x181818FF
  elevatedSurface := 0x1E1E1EFF
  sidebar         := 0x181818FF
  header          := 0x141414FF
  border          := 0x262626FF
  borderSubtle    := 0x262626FF
  focusRing       := 0x86AEE4FF
  textPrimary     := 0xF4F4F5FF
  textSecondary   := 0x8E8E93FF
  textMuted       := 0x636366FF
  accent          := 0x86AEE4FF
  accentMuted     := 0x86AEE433
  codeBg          := 0x1E1E1EFF
  diffAddBg       := 0x199E7021
  diffAddText     := 0x199E70FF
  diffDelBg       := 0xE05D5D21
  diffDelText     := 0xE05D5DFF
  diffHunkBg      := 0x26262659
  diffHunkText    := 0xF4F4F5FF
  danger          := 0xE05D5DFF
  warning         := 0xC98500FF
  success         := 0x199E70FF
  shadowColor     := 0x0000007F
  rowActive       := 0x1E1E1EFF
  textStrong      := 0xF4F4F5FF
  textFaint       := 0x636366FF
  borderStrong    := 0x262626FF
  plusBg          := 0x1E1E1EFF
  sendBg          := 0xF4F4F5FF
  sendFg          := 0x141414FF
}

/-- Desktop Obsidian: canvas `#1C1C1E`, surface `#161618`, hover `#2C2C2E`. -/
def obsidianDesktopPalette : Palette := {
  orbDarkPalette with
  canvas          := 0x1C1C1EFF
  surface         := 0x161618FF
  elevatedSurface := 0x2C2C2EFF
  sidebar         := 0x161618FF
  header          := 0x1C1C1EFF
  codeBg          := 0x2C2C2EFF
  rowActive       := 0x2C2C2EFF
  plusBg          := 0x2C2C2EFF
}

/-- Alias of the operational Obsidian (dark) app palette. -/
def obsidianPalette : Palette := orbDarkPalette

/-- Alabaster app-chrome palette (`0xRRGGBBAA`). `bg` `#F5F6F8`, `surface` `#FFFFFF`,
`surfaceHover` `#ECEEF2`, `1px` border `#DCE0E6`. State accents only. -/
def orbLightPalette : Palette := {
  canvas          := 0xF5F6F8FF
  surface         := 0xFFFFFFFF
  elevatedSurface := 0xECEEF2FF
  sidebar         := 0xFFFFFFFF
  header          := 0xF5F6F8FF
  border          := 0xDCE0E6FF
  borderSubtle    := 0xDCE0E6FF
  focusRing       := 0x2D6FD1FF
  textPrimary     := 0x111318FF
  textSecondary   := 0x5A6070FF
  textMuted       := 0x8890A0FF
  accent          := 0x2D6FD1FF
  accentMuted     := 0x2D6FD126
  codeBg          := 0xECEEF2FF
  diffAddBg       := 0x10855B21
  diffAddText     := 0x10855BFF
  diffDelBg       := 0xCC3B3B21
  diffDelText     := 0xCC3B3BFF
  diffHunkBg      := 0xDCE0E659
  diffHunkText    := 0x111318FF
  danger          := 0xCC3B3BFF
  warning         := 0xB37400FF
  success         := 0x10855BFF
  shadowColor     := 0x1113182D
  rowActive       := 0xECEEF2FF
  textStrong      := 0x111318FF
  textFaint       := 0x8890A0FF
  borderStrong    := 0xDCE0E6FF
  plusBg          := 0xECEEF2FF
  sendBg          := 0x111318FF
  sendFg          := 0xFFFFFFFF
}

/-- Desktop Alabaster: canvas `#F5F5F7`. Surface and hover match the app palette. -/
def alabasterDesktopPalette : Palette := {
  orbLightPalette with
  canvas := 0xF5F5F7FF
  header := 0xF5F5F7FF
}

/-- Alias of the operational Alabaster (light) app palette. -/
def alabasterPalette : Palette := orbLightPalette

/-- Warm Paper editorial palette: `#FBFAF6` paper, `#131110` ink. -/
def warmPaperPalette : Palette := {
  orbLightPalette with
  canvas          := 0xFBFAF6FF
  surface         := 0xFBFAF6FF
  elevatedSurface := 0xF3F1EAFF
  sidebar         := 0xFBFAF6FF
  header          := 0xFBFAF6FF
  border          := 0xE4E0D6FF
  borderSubtle    := 0xE4E0D6FF
  textPrimary     := 0x131110FF
  textSecondary   := 0x5C564CFF
  textMuted       := 0x8A8478FF
  textStrong      := 0x131110FF
  textFaint       := 0x8A8478FF
  codeBg          := 0xF3F1EAFF
  diffHunkText    := 0x131110FF
  shadowColor     := 0x1311102D
  sendBg          := 0x131110FF
  sendFg          := 0xFBFAF6FF
}

/-- Warm Charcoal editorial palette: `#131110` ground, `#EDEBE4` ink. -/
def warmCharcoalPalette : Palette := {
  orbDarkPalette with
  canvas          := 0x131110FF
  surface         := 0x131110FF
  elevatedSurface := 0x1C1917FF
  sidebar         := 0x131110FF
  header          := 0x131110FF
  border          := 0x2A2623FF
  borderSubtle    := 0x2A2623FF
  textPrimary     := 0xEDEBE4FF
  textSecondary   := 0xB7B2A6FF
  textMuted       := 0x8A8478FF
  textStrong      := 0xEDEBE4FF
  textFaint       := 0x8A8478FF
  codeBg          := 0x1C1917FF
  diffHunkBg      := 0x2A262359
  diffHunkText    := 0xEDEBE4FF
  sendBg          := 0xEDEBE4FF
  sendFg          := 0x131110FF
}

/-- Replace only the alpha component of a packed `0xRRGGBBAA` color. -/
@[inline] def withAlpha (c : Color) (alpha : UInt32) : Color :=
  (c &&& 0xFFFFFF00) ||| (alpha &&& 0xFF)

/-- Canonical Orb Dark theme. -/
def orbDarkTheme : Theme := {
  isDark := true
  palette := orbDarkPalette
}

/-- Canonical Orb Light theme. -/
def orbLightTheme : Theme := {
  isDark := false
  palette := orbLightPalette
}

namespace Theme

/-- Operational Obsidian (dark) theme. Same tokens as `orbDarkTheme`. -/
def obsidianDark : Theme := orbDarkTheme

/-- Operational Alabaster (light) theme. Same tokens as `orbLightTheme`. -/
def alabasterLight : Theme := orbLightTheme

/-- Warm Paper editorial theme for long-form docs (`ScribeDesktop`). -/
def warmPaperEditorial : Theme := {
  isDark := false
  palette := warmPaperPalette
}

/-- Warm Charcoal editorial theme for long-form docs (`ScribeDesktop`). -/
def warmCharcoalEditorial : Theme := {
  isDark := true
  palette := warmCharcoalPalette
}

/-- The live Wayland shell uses the same Linux surface alphas as the WebKit/hybrid client
(`orb/src/styles.css` `[data-platform="linux"]`): frosted sidebar (`78%` dark / `72%` light)
over Hyprland Kawase blur with vibrancy, and a solid `100%` opaque main surface (`canvas`/`header`).
Headless golden renders keep the opaque parity palette; the runtime applies this theme only
for a real compositor window. -/
def withWindowEffects (t : Theme) : Theme :=
  let mainAlpha : UInt32 := 255
  let sidebarAlpha : UInt32 := if t.isDark then 199 else 184
  -- The opaque light sidebar is `--bg-sidebar` (`#f6f6f4`) already composited at 72% over white;
  -- the frosted one starts from the raw token, or the tint would be applied twice.
  let sidebarTint : Color := if t.isDark then t.palette.sidebar else 0xF6F6F4FF
  { t with palette :=
      { t.palette with
        canvas := withAlpha t.palette.canvas mainAlpha
        header := withAlpha t.palette.header mainAlpha
        sidebar := withAlpha sidebarTint sidebarAlpha } }

@[inline] def bodyText (t : Theme) : TextStyle :=
  { fontId := t.typo.fontSans, sizeSub := t.typo.base, lineHeightSub := t.typo.lineBase,
    weight := 400, color := t.palette.textPrimary, monospace := false }

@[inline] def secondaryText (t : Theme) : TextStyle :=
  { fontId := t.typo.fontSans, sizeSub := t.typo.sm, lineHeightSub := t.typo.lineTight,
    weight := 400, color := t.palette.textSecondary, monospace := false }

@[inline] def mutedText (t : Theme) : TextStyle :=
  { fontId := t.typo.fontSans, sizeSub := t.typo.xs, lineHeightSub := t.typo.lineTight,
    weight := 400, color := t.palette.textMuted, monospace := false }

@[inline] def headingText (t : Theme) : TextStyle :=
  { fontId := t.typo.fontSans, sizeSub := t.typo.lg, lineHeightSub := t.typo.lineHeading,
    weight := 600, color := t.palette.textPrimary, monospace := false }

@[inline] def codeText (t : Theme) : TextStyle :=
  { fontId := t.typo.fontMono, sizeSub := t.typo.sm, lineHeightSub := t.typo.lineBase,
    weight := 400, color := t.palette.textPrimary, monospace := true,
    role := .monoCode, tabularNums := true, ligatures := true }

/-- Long-form prose: Michelangelus (`editorialFamily`), literary measure. -/
@[inline] def editorialText (t : Theme) : TextStyle :=
  { fontId := t.typo.fontSans, sizeSub := t.typo.md, lineHeightSub := t.typo.lineRelaxed,
    weight := 400, color := t.palette.textPrimary, monospace := false,
    role := .editorialProse, tabularNums := false, ligatures := true }

/-- Timers and metrics: Lilex with OpenType `tnum`. -/
@[inline] def telemetryNumberText (t : Theme) : TextStyle :=
  { fontId := t.typo.fontMono, sizeSub := t.typo.sm, lineHeightSub := t.typo.lineTight,
    weight := 400, color := t.palette.textSecondary, monospace := true,
    role := .monoCode, tabularNums := true, ligatures := true }

/-- Crisp `1px` `--focus-border` when `focused`, else `normalColor`. Outer halo stays `0`
(`Theme.focusChrome.outerHaloWidth`). -/
@[inline] def quietFocusBorder (theme : Theme) (focused : Bool)
    (normalColor : Color := theme.palette.border) : BorderStyle :=
  BorderStyle.uniform (pxToSub theme.focusChrome.borderWidth)
    (if focused then theme.palette.accent else normalColor)

@[inline] def cardBox (t : Theme) : BoxStyle :=
  { axis := .column,
    padding := Edges.all (12 * subPerPx),
    gap := 8 * subPerPx,
    background := t.palette.surface,
    radii := CornerRadii.uniform t.radiusMd,
    border := BorderStyle.uniform t.borderWidth t.palette.border }

end Theme

end LeanUI
