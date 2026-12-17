import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.V2Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
/-!
# LeanUI.Kit.Theme — Locked `ui-style` Presets, 3-Font Triad, HarfBuzz Centering & `tokens.json`

Provides the three canonical `ui-style` visual presets shared across Orb, Scribe, Folio Photos,
Fuji Bridge, Flea, and Murmure:
1. **Operational** (`PresetKind.operational`):
   - Dark: frosted `#121313` @ `78%` (`0x121313C7`) sidebar over compositor blur, `100%` opaque
     `#141414` canvas, `#2C2C2C` / `#2F2F2F` `1px` borders, `#D8D8D7` primary / `#E6E6E5` strong ink.
   - Light: frosted `#F6F6F4` @ `86%` (`0xF6F6F4DB`) sidebar over compositor blur, `100%` opaque
     `#FFFFFF` canvas, `#E0DFD9` `1px` borders, `#242423` primary / `#101010` strong ink.
2. **Editorial** (`PresetKind.editorial`):
   - Dark: `#131110` Warm Charcoal reading stage with `#EDEBE4` ink and `#121313C7` frosted sidebar.
   - Light: `#FBFAF6` Warm Paper reading stage with `#131110` ink, `#E4E0D6` hairline border, and
     `#F6F6F4DB` (`86%`) frosted sidebar.
3. **Darkroom** (`PresetKind.darkroom`):
   - Pure `#0B0B0C` (`0x0B0B0CFF`) fullscreen photography viewer stage with `#18181BE6` HUD chrome.

Also provides the canonical 3-font triad (`IBM Plex Sans`, `Michelangelus`, `Lilex` with `tnum`/`calt`),
HarfBuzz-measured glyph centering helpers (zero `len * 0.55` heuristics), and a deterministic
`emitTokensJson` exporter (`0` FFI in pure definitions).
-/
namespace LeanUI.Kit.Theme

open LeanUI

/-- Color mode (`dark` Obsidian / Warm Charcoal vs `light` Alabaster / Warm Paper). -/
inductive ThemeMode where
  | dark
  | light
  deriving DecidableEq, Repr, Inhabited

namespace ThemeMode

@[inline] def isDark : ThemeMode → Bool
  | .dark => true
  | .light => false

@[inline] def isLight : ThemeMode → Bool
  | .dark => false
  | .light => true

@[inline] def toggle : ThemeMode → ThemeMode
  | .dark => .light
  | .light => .dark

@[inline] def ofIsLight (light : Bool) : ThemeMode :=
  if light then .light else .dark

end ThemeMode

/-- The three locked `ui-style` presets. -/
inductive PresetKind where
  | operational
  | editorial
  | darkroom
  deriving DecidableEq, Repr, Inhabited

/-- Canonical 3-font triad across all personal desktop apps (zero Font Awesome dependency). -/
structure FontTriad where
  uiSans : String := "IBM Plex Sans"
  editorialSerif : String := "Michelangelus"
  metricsMono : String := "Lilex"
  sansFontconfig : String := "IBM Plex Sans,Inter,sans-serif"
  sansMediumFontconfig : String := "IBM Plex Sans,Inter,sans-serif:weight=medium"
  sansSemiboldFontconfig : String := "IBM Plex Sans,Inter,sans-serif:weight=demibold"
  sansBoldFontconfig : String := "IBM Plex Sans,Inter,sans-serif:weight=bold"
  serifFontconfig : String := "Michelangelus,IBM Plex Serif,Georgia,serif"
  monoFontconfig : String := "Lilex Nerd Font,Lilex,IBM Plex Mono,DejaVu Sans Mono,monospace"
  monoOpenTypeFeatures : String := "tnum,calt,liga"
  deriving DecidableEq, Repr, Inhabited

/-- Canonical locked font triad instance. -/
def canonicalFonts : FontTriad := {}

/-- Locked frosted sidebar alpha bytes: `0xC7` (`199/255 ≈ 78%`) Dark, `0xDB` (`219/255 ≈ 86%`) Light. -/
@[inline] def frostedSidebarAlpha (mode : ThemeMode) : UInt32 :=
  match mode with
  | .dark => 0xC7
  | .light => 0xDB

/-- Locked frosted sidebar RGBA color (`#121313` @ `78%` Dark, `#F6F6F4` @ `86%` Light). -/
@[inline] def frostedSidebarColor (mode : ThemeMode) : Color :=
  match mode with
  | .dark => 0x121313C7
  | .light => 0xF6F6F4DB

/-- Pure `#0B0B0C` Darkroom viewer palette for fullscreen photography inspection. -/
def darkroomPalette : Palette := {
  orbDarkPalette with
  canvas          := 0x0B0B0CFF
  surface         := 0x141416FF
  elevatedSurface := 0x1C1C1FFF
  sidebar         := 0x0B0B0CE6
  header          := 0x0B0B0CFF
  border          := 0x27272AFF
  borderSubtle    := 0x222225FF
  focusRing       := 0x5B5B5BFF
  textPrimary     := 0xECECEBFF
  textSecondary   := 0xA1A1AAFF
  textMuted       := 0x71717AFF
  textStrong      := 0xFAFAFAFF
  textFaint       := 0x52525BFF
  rowActive       := 0x242428FF
}

/-- Resolve a `LeanUI.Theme` for `(preset, mode)`. When `frosted := true` (live Wayland compositor
or frosted shell goldens), the sidebar carries the exact `78%` (`0xC7`) / `86%` (`0xDB`) alpha while
the main canvas remains `100%` opaque (`0xFF`). -/
def resolveTheme (preset : PresetKind) (mode : ThemeMode) (frosted : Bool := true) : LeanUI.Theme :=
  let base : LeanUI.Theme :=
    match preset, mode with
    | .operational, .dark =>
      { isDark := true,
        palette := { orbDarkPalette with
          canvas := 0x141414FF,
          header := 0x141414FF,
          border := 0x2C2C2CFF,
          borderSubtle := 0x2C2C2CFF } }
    | .operational, .light =>
      { isDark := false,
        palette := { orbLightPalette with
          canvas := 0xFFFFFFFF,
          header := 0xFFFFFFFF,
          border := 0xE0DFD9FF,
          borderSubtle := 0xE0DFD9FF } }
    | .editorial, .dark =>
      { isDark := true,
        palette := { warmCharcoalPalette with
          canvas := 0x131110FF,
          header := 0x131110FF,
          surface := 0x1A1816FF,
          elevatedSurface := 0x211E1BFF,
          border := 0x2C2825FF,
          borderSubtle := 0x282421FF } }
    | .editorial, .light =>
      { isDark := false,
        palette := { warmPaperPalette with
          canvas := 0xFBFAF6FF,
          header := 0xFBFAF6FF,
          surface := 0xF5F3ECFF,
          elevatedSurface := 0xEFECE3FF,
          border := 0xE0DFD9FF,
          borderSubtle := 0xE4E0D6FF,
          textPrimary := 0x131110FF,
          textStrong := 0x101010FF } }
    | .darkroom, _ =>
      { isDark := true, palette := darkroomPalette }
  if !frosted || preset == .darkroom then base
  else
    { base with
      palette := { base.palette with
        canvas := withAlpha base.palette.canvas 0xFF,
        header := withAlpha base.palette.header 0xFF,
        sidebar := frostedSidebarColor mode } }

/-- UI chrome text (`13px / 18px`, `IBM Plex Sans`). -/
@[inline] def uiText (t : LeanUI.Theme) (color : Color := t.palette.textPrimary)
    (weight : Nat := 400) : TextStyle :=
  { (LeanUI.Theme.bodyText t) with
    sizeSub := pxToSub 13,
    lineHeightSub := pxToSub 18,
    weight := weight,
    color := color,
    role := .uiChrome }

/-- Compact UI caption / badge text (`11.5px / 16px`, `IBM Plex Sans`). -/
@[inline] def captionText (t : LeanUI.Theme) (color : Color := t.palette.textMuted)
    (weight : Nat := 400) : TextStyle :=
  { (LeanUI.Theme.mutedText t) with
    sizeSub := 11 * subPerPx + 32,
    lineHeightSub := pxToSub 16,
    weight := weight,
    color := color,
    role := .uiChrome }

/-- Editorial display/prose text (`Michelangelus`). -/
@[inline] def serifText (t : LeanUI.Theme) (sizePx : Nat := 16) (linePx : Nat := 24)
    (color : Color := t.palette.textPrimary) (weight : Nat := 400) : TextStyle :=
  { (LeanUI.Theme.editorialText t) with
    sizeSub := pxToSub sizePx,
    lineHeightSub := pxToSub linePx,
    weight := weight,
    color := color,
    role := .editorialProse }

/-- Tabular metric / code / EXIF / timestamp text (`Lilex` with `tnum` and `calt`). -/
@[inline] def tabularMonoText (t : LeanUI.Theme) (sizePx : Nat := 12) (linePx : Nat := 16)
    (color : Color := t.palette.textSecondary) : TextStyle :=
  { (LeanUI.Theme.codeText t) with
    sizeSub := pxToSub sizePx,
    lineHeightSub := pxToSub linePx,
    color := color,
    monospace := true,
    role := .monoCode,
    tabularNums := true,
    ligatures := true }

/-! ## HarfBuzz-Measured Glyph Advance & Optical Pill Centering -/

/-- Exact horizontal advance (in `1/64` logical `SubPx`) of a list of HarfBuzz-shaped `InlineRun`s.
Never uses `String.length * 0.55` character-count approximations. -/
def measuredRunsAdvanceSub (runs : List InlineRun) : SubPx :=
  runs.foldl (fun acc r =>
    acc + r.glyphs.foldl (fun gAcc g => gAcc + g.xAdvance) 0) 0

/-- Exact horizontal offset (`SubPx`) that centers `textAdvanceSub` inside `boxWidthSub`. -/
@[inline] def centeredOffsetSub (boxWidthSub textAdvanceSub : SubPx) : SubPx :=
  if boxWidthSub > textAdvanceSub then (boxWidthSub - textAdvanceSub) / 2 else 0

/-- Compute an exact pill width (`SubPx`) from HarfBuzz-measured runs plus horizontal padding and
optional leading icon + gap, clamped to `minWidthSub`. -/
def measuredPillWidthSub (runs : List InlineRun) (padXSub : SubPx := pxToSub 10)
    (iconAndGapSub : SubPx := 0) (minWidthSub : SubPx := pxToSub 28) : SubPx :=
  max minWidthSub (measuredRunsAdvanceSub runs + 2 * padXSub + iconAndGapSub)

/-- Build a single-line intrinsically sized `WidgetNode.text` whose flex container (`align := .center`,
`justify := .center`) centers the real HarfBuzz glyph advance cleanly without fixed-width guesswork. -/
def measuredLabel (lineHeightSub : SubPx) (runs : List InlineRun) (grow : Nat := 0) : WidgetNode :=
  WidgetNode.text
    { BoxStyle.row 0 with
      grow := grow,
      minHeight := lineHeightSub,
      maxHeight := lineHeightSub }
    lineHeightSub
    runs

/-- Synthetic pre-shaping run tag replaced by the runtime's HarfBuzz shaper (`shapeWidgetTree`)
before layout runs, so flex `justify := .center` centers the true HarfBuzz advance! -/
def unshapedRun (style : TextStyle) (text : String) : InlineRun :=
  let charAdv : SubPx := max (6 * subPerPx) ((style.sizeSub * 55) / 100)
  let cs := text.toList
  let arr := cs.toArray
  let glyphs : List ShapedGlyph :=
    cs.mapIdx fun idx c =>
      let isBase := isGraphemeBoundaryAt arr idx
      { glyphId := c.toNat
        cluster := if isBase then idx else prevGraphemePos arr idx
        xAdvance := if isBase then charAdv else 0
        isBreakOpportunity := c == ' '
        isHardBreak := false }
  { scalarLen := some cs.length
    glyphs := glyphs
    style := style
    allowBreakAfter := false
    hardBreakAfter := false
    isSynthetic := true }

/-! ## Hex / CSS Formatting & `tokens.json` Generator -/

private def hexByte (b : Nat) : String :=
  let digits := #['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F']
  let hi := digits[(b / 16) % 16]?.getD '0'
  let lo := digits[b % 16]?.getD '0'
  String.ofList [hi, lo]

/-- Format a packed `0xRRGGBBAA` color as `"#RRGGBB"` when opaque or `"#RRGGBBAA"` when translucent. -/
def formatHexColor (c : Color) : String :=
  let n := c.toNat
  let r := (n / 0x1000000) % 256
  let g := (n / 0x10000) % 256
  let b := (n / 0x100) % 256
  let a := n % 256
  if a == 255 then
    "#" ++ hexByte r ++ hexByte g ++ hexByte b
  else
    "#" ++ hexByte r ++ hexByte g ++ hexByte b ++ hexByte a

/-- Format a packed `0xRRGGBBAA` color as CSS `rgba(r, g, b, alpha)`. -/
def formatCssRgba (c : Color) : String :=
  let n := c.toNat
  let r := (n / 0x1000000) % 256
  let g := (n / 0x10000) % 256
  let b := (n / 0x100) % 256
  let a := n % 256
  if a == 255 then
    "#" ++ hexByte r ++ hexByte g ++ hexByte b
  else
    let pct := (a * 1000 + 127) / 255
    let whole := pct / 1000
    let frac := pct % 1000
    let fracStr :=
      let s := toString frac
      String.ofList (List.replicate (3 - min 3 s.length) '0') ++ s
    s!"rgba({r}, {g}, {b}, {whole}.{fracStr})"

private def jsonField (k v : String) : String :=
  s!"\"{k}\": \"{v}\""

private def jsonNatField (k : String) (v : Nat) : String :=
  s!"\"{k}\": {v}"

private def paletteJson (p : Palette) : String :=
  "{\n" ++
  "      " ++ jsonField "canvas" (formatHexColor p.canvas) ++ ",\n" ++
  "      " ++ jsonField "sidebar" (formatHexColor p.sidebar) ++ ",\n" ++
  "      " ++ jsonField "sidebarCss" (formatCssRgba p.sidebar) ++ ",\n" ++
  "      " ++ jsonNatField "sidebarAlphaByte" (p.sidebar.toNat % 256) ++ ",\n" ++
  "      " ++ jsonField "surface" (formatHexColor p.surface) ++ ",\n" ++
  "      " ++ jsonField "elevatedSurface" (formatHexColor p.elevatedSurface) ++ ",\n" ++
  "      " ++ jsonField "header" (formatHexColor p.header) ++ ",\n" ++
  "      " ++ jsonField "border" (formatHexColor p.border) ++ ",\n" ++
  "      " ++ jsonField "borderSubtle" (formatHexColor p.borderSubtle) ++ ",\n" ++
  "      " ++ jsonField "borderStrong" (formatHexColor p.borderStrong) ++ ",\n" ++
  "      " ++ jsonField "focusRing" (formatHexColor p.focusRing) ++ ",\n" ++
  "      " ++ jsonField "textStrong" (formatHexColor p.textStrong) ++ ",\n" ++
  "      " ++ jsonField "textPrimary" (formatHexColor p.textPrimary) ++ ",\n" ++
  "      " ++ jsonField "textSecondary" (formatHexColor p.textSecondary) ++ ",\n" ++
  "      " ++ jsonField "textMuted" (formatHexColor p.textMuted) ++ ",\n" ++
  "      " ++ jsonField "textFaint" (formatHexColor p.textFaint) ++ ",\n" ++
  "      " ++ jsonField "rowActive" (formatHexColor p.rowActive) ++ ",\n" ++
  "      " ++ jsonField "accent" (formatHexColor p.accent) ++ ",\n" ++
  "      " ++ jsonField "accentMuted" (formatHexColor p.accentMuted) ++ ",\n" ++
  "      " ++ jsonField "success" (formatHexColor p.success) ++ ",\n" ++
  "      " ++ jsonField "warning" (formatHexColor p.warning) ++ ",\n" ++
  "      " ++ jsonField "danger" (formatHexColor p.danger) ++ "\n" ++
  "    }"

/-- Deterministic `tokens.json` export consumed by Flea, Scribe web canvas, and CI parity tests. -/
def emitTokensJson : String :=
  let opDark := (resolveTheme .operational .dark true).palette
  let opLight := (resolveTheme .operational .light true).palette
  let edDark := (resolveTheme .editorial .dark true).palette
  let edLight := (resolveTheme .editorial .light true).palette
  let dr := (resolveTheme .darkroom .dark false).palette
  "{\n" ++
  "  \"schemaVersion\": 2,\n" ++
  "  \"fonts\": {\n" ++
  "    " ++ jsonField "uiSans" canonicalFonts.uiSans ++ ",\n" ++
  "    " ++ jsonField "editorialSerif" canonicalFonts.editorialSerif ++ ",\n" ++
  "    " ++ jsonField "metricsMono" canonicalFonts.metricsMono ++ ",\n" ++
  "    " ++ jsonField "monoOpenTypeFeatures" canonicalFonts.monoOpenTypeFeatures ++ "\n" ++
  "  },\n" ++
  "  \"geometry\": {\n" ++
  "    \"sidebarDefaultPx\": 220,\n" ++
  "    \"sidebarMinPx\": 160,\n" ++
  "    \"sidebarMaxPx\": 420,\n" ++
  "    \"sidebarResizeGrabPx\": 4,\n" ++
  "    \"topbarHeightPx\": 35,\n" ++
  "    \"rowHeightPx\": 30,\n" ++
  "    \"rowRadiusFrostedPx\": 9,\n" ++
  "    \"focusBorderPx\": 1,\n" ++
  "    \"focusOuterHaloPx\": 0,\n" ++
  "    \"commandPaletteWidthPx\": 560\n" ++
  "  },\n" ++
  "  \"presets\": {\n" ++
  "    \"operational\": {\n" ++
  "      \"dark\": " ++ paletteJson opDark ++ ",\n" ++
  "      \"light\": " ++ paletteJson opLight ++ "\n" ++
  "    },\n" ++
  "    \"editorial\": {\n" ++
  "      \"dark\": " ++ paletteJson edDark ++ ",\n" ++
  "      \"light\": " ++ paletteJson edLight ++ "\n" ++
  "    },\n" ++
  "    \"darkroom\": {\n" ++
  "      \"dark\": " ++ paletteJson dr ++ "\n" ++
  "    }\n" ++
  "  }\n" ++
  "}\n"

/-! ## Live XDG Desktop Portal `org.freedesktop.appearance` `color-scheme` Sync -/

private def parsePortalColorSchemeOutput (out : String) : Option ThemeMode :=
  let trimmed := out.trimAscii.toString
  -- `busctl --user call ...` outputs e.g. `v u 1` (1 = dark, 2 = light)
  -- `gdbus call ...` outputs e.g. `(<<uint32 1>>,)` or `(<<uint32 2>>,)`
  if trimmed.endsWith " 1" || (trimmed.splitOn "uint32 1").length > 1 then some .dark
  else if trimmed.endsWith " 2" || (trimmed.splitOn "uint32 2").length > 1 then some .light
  else none

private def gtkThemeNameIsDark (s : String) : Bool :=
  let lc := s.trimAscii.toString.toLower
  (lc.splitOn ":dark").length > 1 || lc.endsWith "-dark" || lc == "dark"

private def readGtkIniPrefersDark (path : System.FilePath) : IO (Option Bool) := do
  if !(← path.pathExists) then return none
  let content ← try IO.FS.readFile path catch _ => pure ""
  for rawLine in content.splitOn "\n" do
    let ln := rawLine.trimAscii.toString
    if ln.startsWith "gtk-application-prefer-dark-theme" then
      let val := ((ln.splitOn "=")[1]?.getD "").trimAscii.toString.toLower
      if val == "1" || val == "true" then return some true
      if val == "0" || val == "false" then return some false
    else if ln.startsWith "gtk-theme-name" then
      let val := ((ln.splitOn "=")[1]?.getD "").trimAscii.toString
      return some (gtkThemeNameIsDark val)
  return none

/-- Query system Dark/Light mode via `LEANUI_COLOR_SCHEME` / `ORB_COLOR_SCHEME`, XDG Desktop Portal
`org.freedesktop.portal.Settings.Read("org.freedesktop.appearance", "color-scheme")`, and GTK settings
fallback (zero GTK library dependency). -/
def detectSystemThemeMode (fallback : ThemeMode := .dark) : IO ThemeMode := do
  let env1 ← IO.getEnv "LEANUI_COLOR_SCHEME"
  let env2 ← IO.getEnv "ORB_COLOR_SCHEME"
  let envOverride := env1.orElse fun _ => env2
  if let some raw := envOverride then
    let lc := raw.trimAscii.toString.toLower
    if lc == "light" then return .light
    if lc == "dark" then return .dark
  if (← IO.getEnv "DBUS_SESSION_BUS_ADDRESS").isSome then
    let busRes ← try
      let out ← IO.Process.output {
        cmd := "busctl"
        args := #["--user", "call", "org.freedesktop.portal.Desktop",
                  "/org/freedesktop/portal/desktop", "org.freedesktop.portal.Settings",
                  "Read", "ss", "org.freedesktop.appearance", "color-scheme"]
      }
      pure (if out.exitCode == 0 then parsePortalColorSchemeOutput out.stdout else none)
    catch _ => pure none
    if let some m := busRes then return m
  if let some gtkEnv := ← IO.getEnv "GTK_THEME" then
    if !gtkEnv.isEmpty then
      return if gtkThemeNameIsDark gtkEnv then .dark else .light
  let home := (← IO.getEnv "HOME").getD "/tmp"
  let cfgBase : System.FilePath :=
    match ← IO.getEnv "XDG_CONFIG_HOME" with
    | some c => if c.isEmpty then System.FilePath.mk home / ".config" else System.FilePath.mk c
    | none => System.FilePath.mk home / ".config"
  for rel in ["gtk-4.0/settings.ini", "gtk-3.0/settings.ini"] do
    if let some prefDark ← readGtkIniPrefersDark (cfgBase / rel) then
      return if prefDark then .dark else .light
  return fallback

end LeanUI.Kit.Theme
