import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Text
import LeanUI.Vulkan
import LeanUI.Kit.Theme
import LeanUI.Kit.AppShell
import LeanUI.Kit.Shaper
/-!
# LeanUI.Headless: render a widget tree to a PNG without a window

The smallest path from a `WidgetNode` tree to pixels, with no Wayland compositor:

```
WidgetNode ──shape──▶ WidgetNode ──layout──▶ ComputedBox ──lower──▶ Scene ──raster──▶ PNG
          (HarfBuzz)           (flexbox)            (prims)     (Vulkan or CPU)
```

* `layoutFrame` shapes the text, lays the tree out and lowers it to a `SceneOutput`
  (primitives, hit regions, tab order). Everything after shaping is pure.
* `writePng` rasterises a frame with the Vulkan offscreen pipeline (lavapipe is enough) and falls
  back to the CPU reference rasteriser when no Vulkan device exists.
* `treeJson` / `layoutJson` dump the widget tree and the computed layout as JSON, for tests and for
  coding agents that cannot look at the PNG.
* `App` is the tiny model/update/view contract the examples use. `App.replay` feeds it scripted
  `Step`s (`click:<id>`, `click@<x>,<y>`, `text:<utf8>`), which is how the example screenshots are
  produced without any input device.

Nothing here talks to the compositor, so the same code runs in CI and on a bare VM.
-/
namespace LeanUI.Headless

open LeanUI
open LeanUI.Kit.Shaper

/-- Where and how to render. Sizes are logical pixels; `scale120` is 120 for 1.0x, 240 for 2.0x. -/
structure Options where
  widthPx : Nat := 640
  heightPx : Nat := 400
  scale120 : Nat := 120
  theme : Theme := Theme.obsidianDark
  focus : FocusState := {}
  images : ImageStore := #[]
  /-- Skip Vulkan and use the CPU reference rasteriser. -/
  cpuOnly : Bool := false

/-- One laid-out frame. `tree` is the shaped tree that was laid out. -/
structure Frame where
  tree : WidgetNode
  box : ComputedBox
  out : SceneOutput
  atlas : Text.GlyphAtlasCache
  devW : Nat
  devH : Nat

/-- An empty glyph atlas of the size the golden renderer uses. -/
def freshAtlas : Text.GlyphAtlasCache := { pageWidth := 1024, pageHeight := 1024, pad := 1 }

/-- Shape `root`, lay it out in the window described by `opts` and lower it to primitives. -/
def layoutFrame (fonts : KitFontBank) (atlas : Text.GlyphAtlasCache) (opts : Options)
    (root : WidgetNode) : IO Frame := do
  let sc := max 1 opts.scale120
  let (atlas', shaped) ← toTreeShaper fonts atlas sc root
  let (box, out) :=
    renderWidgetTree sc (pxToSub opts.widthPx) (pxToSub opts.heightPx) opts.focus opts.theme shaped
  return { tree := shaped, box, out, atlas := atlas',
           devW := max 1 ((opts.widthPx * sc) / 120), devH := max 1 ((opts.heightPx * sc) / 120) }

/-- The widget under the logical-pixel point `(xPx, yPx)`, if any (topmost hit region wins). -/
def hitAt (fr : Frame) (xPx yPx : Int) : Option WidgetId :=
  fr.out.hitTest (Int32.ofInt (xPx * 64)) (Int32.ofInt (yPx * 64))

/-- Rasterise `fr` to `outFile`. Returns the backend that produced the pixels (`"gpu"` or `"cpu"`). -/
def writePng (fr : Frame) (opts : Options) (outFile : System.FilePath) : IO String := do
  if let some parent := outFile.parent then
    IO.FS.createDirAll parent
  let clear := opts.theme.palette.canvas
  -- Render on the GPU first. The readback object is destroyed exactly once, on whichever path
  -- ends the render, and before any file is written, so a failing `writeFramebufferPNG` (a bad
  -- `--out`) can neither double-free it nor be swallowed by the fallback.
  let mut gpuFb? := none
  if !opts.cpuOnly then
    if let .ok rb0 ← Vk.createOffscreenReadback false true then
      let rendered ← try
          pure (some (← Vk.renderOffscreenInstanced rb0 fr.devW fr.devH clear fr.atlas fr.out.prims
            (images := opts.images)))
        catch _ => pure none
      match rendered with
      | some (rb1, res) =>
        Vk.destroyOffscreenReadback rb1
        if let .ok gpuFb := res then
          gpuFb? := some gpuFb
      | none => Vk.destroyOffscreenReadback rb0
  if let some gpuFb := gpuFb? then
    let ctx : Vulkan.VulkanContext := { width := fr.devW, height := fr.devH, framebuffer := gpuFb }
    Vulkan.writeFramebufferPNG ctx outFile
    return "gpu"
  let (fb, _) := Vulkan.rasterizeScene fr.devW fr.devH clear fr.atlas fr.out.prims opts.images
  let ctx : Vulkan.VulkanContext := { width := fr.devW, height := fr.devH, framebuffer := fb }
  Vulkan.writeFramebufferPNG ctx outFile
  return "cpu"

/-! ## JSON dumps -/

private def hex4 (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList (List.replicate (4 - ds.length) '0' ++ ds)

/-- A JSON string literal. -/
def jsonStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\t' then out := out ++ "\\t"
    else if c == '\r' then out := out ++ "\\r"
    else if c.toNat < 32 then out := out ++ "\\u" ++ hex4 c.toNat
    else out := out.push c
  return out.push '"'

/-- A sub-pixel quantity (1/64 px) as a decimal pixel count, at most two decimals. -/
def fmtSub (v : Int) : String :=
  let a := v.natAbs
  let hundredths := (a % 64) * 100 / 64
  let frac :=
    if hundredths == 0 then ""
    else if hundredths < 10 then s!".0{hundredths}"
    else if hundredths % 10 == 0 then s!".{hundredths / 10}"
    else s!".{hundredths}"
  (if v < 0 then "-" else "") ++ toString (a / 64) ++ frac

private def rectSubJson (r : Rect) : String :=
  s!"\{\"x\":{fmtSub r.x},\"y\":{fmtSub r.y},\"w\":{fmtSub r.w},\"h\":{fmtSub r.h}}"

private def rectDevJson (r : Rect) : String :=
  s!"\{\"x\":{r.x},\"y\":{r.y},\"w\":{r.w},\"h\":{r.h}}"

/-- The constructor name of a payload, as used in the JSON dumps. -/
def payloadKind : WidgetPayload → String
  | .container => "container"
  | .rrect .. => "rrect"
  | .shadow .. => "shadow"
  | .linearGradient .. => "linearGradient"
  | .text .. => "text"
  | .iconMask .. => "iconMask"
  | .vectorIcon .. => "vectorIcon"
  | .treeDecoration .. => "treeDecoration"
  | .image .. => "image"
  | .scrollClip .. => "scrollClip"
  | .roundedClip .. => "roundedClip"
  | .opacityLayer .. => "opacityLayer"

/-- The text of a payload built from `unshapedRun`s. Shaped runs hold glyph ids, so dump the tree
that the app built, before `layoutFrame` shapes it. -/
def payloadText : WidgetPayload → String
  | .text _ runs _ =>
    "".intercalate (runs.map fun r => String.ofList (r.glyphs.map fun g => Char.ofNat g.glyphId))
  | _ => ""

private def pad (depth : Nat) : String := "".pushn ' ' (2 * depth)

/-- The widget tree as JSON, one node per line. Dump the tree the app built (before shaping) to
get the label text. -/
def treeJson (depth : Nat := 0) : WidgetNode → String
  | .mk id foc hit _ payload children =>
    let txt := payloadText payload
    let idS := match id with | some i => s!",\"id\":{i}" | none => ""
    let txtS := if txt.isEmpty then "" else s!",\"text\":{jsonStr txt}"
    let head := s!"\{\"kind\":\"{payloadKind payload}\"{idS},\"focusable\":{foc},\"hitTestable\":{hit}{txtS}"
    if children.isEmpty then head ++ "}"
    else
      let kids := childrenJson (depth + 1) children
      head ++ ",\"children\":[\n" ++ ",\n".intercalate kids ++ "\n" ++ pad depth ++ "]}"
where
  childrenJson (d : Nat) : List WidgetNode → List String
    | [] => []
    | c :: cs => (pad d ++ treeJson d c) :: childrenJson d cs

/-- The computed layout as JSON: for every node its kind, id, logical rect (px) and device rect
(px). `orig` is the tree the app built and `box` the layout of its shaped copy; the two have the
same shape, so they are walked together. -/
def layoutJson (depth : Nat := 0) : WidgetNode → ComputedBox → String
  | .mk _ foc _ _ payload children, .mk id _ rectSub _ rectDev _ _ lines scrollOff _ _ boxChildren =>
    let txt := payloadText payload
    let idS := match id with | some i => s!",\"id\":{i}" | none => ""
    let txtS := if txt.isEmpty then "" else s!",\"text\":{jsonStr txt}"
    let linesS := if lines.isEmpty then "" else s!",\"lines\":{lines.length}"
    let scrollS := match scrollOff with
      | some (_, oy) => s!",\"scrollOffsetY\":{fmtSub oy}"
      | none => ""
    let head := s!"\{\"kind\":\"{payloadKind payload}\"{idS},\"focusable\":{foc}{txtS},\"rect\":{rectSubJson rectSub},\"deviceRect\":{rectDevJson rectDev}{linesS}{scrollS}"
    if boxChildren.isEmpty then head ++ "}"
    else
      let kids := childrenJson (depth + 1) children boxChildren
      head ++ ",\"children\":[\n" ++ ",\n".intercalate kids ++ "\n" ++ pad depth ++ "]}"
where
  childrenJson (d : Nat) : List WidgetNode → List ComputedBox → List String
    | c :: cs, b :: bs => (pad d ++ layoutJson d c b) :: childrenJson d cs bs
    | _, _ => []

/-- The `hitRegions` and `focusOrder` members of a frame's JSON dump (no enclosing braces). -/
def interactionFields (fr : Frame) : String :=
  let hits := fr.out.hitRegionsSub.map fun (id, r) => s!"\{\"id\":{id},\"rect\":{rectSubJson r}}"
  let order := fr.out.focusableOrder.map toString
  s!"\"hitRegions\":[{",".intercalate hits}],\"focusOrder\":[{",".intercalate order}]"

/-- The whole `--dump-layout` document: one JSON object with the computed `layout` tree, the hit
regions and the tab order. -/
def frameJson (root : WidgetNode) (fr : Frame) : String :=
  "{\"layout\":" ++ layoutJson 0 root fr.box ++ ",\n" ++ interactionFields fr ++ "}"

/-! ## Apps, scripted steps, demos -/

/-- A model/update/view application. `view` is pure, so a frame is a function of the state. -/
structure App (σ : Type) where
  init : σ
  update : σ → Event → σ
  view : Theme → σ → WidgetNode

/-- One scripted user action. -/
inductive Step where
  /-- Activate the widget with this id (what a click on it produces). -/
  | click (id : Nat)
  /-- Click the logical-pixel point; the widget under it, if any, is activated. -/
  | clickAt (x y : Int)
  /-- Committed text input. -/
  | text (s : String)
  deriving Repr

private def parseInt? (s : String) : Option Int :=
  s.trimAscii.toString.toInt?

/-- Parse `click:<id>`, `click@<x>,<y>` or `text:<utf8>`. -/
def Step.parse (s : String) : Except String Step :=
  if s.startsWith "click:" then
    match (s.drop 6).toString.trimAscii.toString.toNat? with
    | some id => .ok (.click id)
    | none => .error s!"bad step '{s}': expected click:<widget id>"
  else if s.startsWith "click@" then
    match (s.drop 6).toString.splitOn "," with
    | [x, y] =>
      match parseInt? x, parseInt? y with
      | some x, some y => .ok (.clickAt x y)
      | _, _ => .error s!"bad step '{s}': expected click@<x>,<y> in logical pixels"
    | _ => .error s!"bad step '{s}': expected click@<x>,<y> in logical pixels"
  else if s.startsWith "text:" then
    .ok (.text (s.drop 5).toString)
  else
    .error s!"unknown step '{s}': use click:<id>, click@<x>,<y> or text:<utf8>"

/-- Parse a comma-separated step list: `click:<id>`, `click@<x>,<y>` (its own comma is kept) and
`text:<utf8>` (which consumes the rest of its element only, so it cannot contain a comma). -/
def parseSteps (s : String) : Except String (List Step) := Id.run do
  let parts := ((s.splitOn ",").map fun e => e.trimAscii.toString).filter (· != "")
  -- `click@<x>,<y>` contains the separator: glue a `click@<x>` to the integer that follows it.
  let mut elems : Array String := #[]
  for p in parts do
    match elems.back? with
    | some last =>
      if last.startsWith "click@" && ((last.drop 6).toString.splitOn ",").length == 1
          && (parseInt? p).isSome then
        elems := elems.pop.push (last ++ "," ++ p)
      else
        elems := elems.push p
    | none => elems := elems.push p
  return elems.toList.mapM Step.parse

/-- Replay `steps` on the app's initial state. `hit` lays a tree out and resolves a logical-pixel
point to the widget under it (needed for `clickAt` only). -/
def App.replay {σ : Type} (app : App σ) (theme : Theme) (steps : List Step)
    (hit : WidgetNode → Int → Int → IO (Option WidgetId)) : IO σ := do
  let mut st := app.init
  for s in steps do
    match s with
    | .click id => st := app.update st (.activate id)
    | .text t => st := app.update st (.text t)
    | .clickAt x y =>
      if let some id ← hit (app.view theme st) x y then
        st := app.update st (.activate id)
  return st

/-- A named, renderable scene: an `App` (or any fixed tree) behind a uniform interface. -/
structure Demo where
  name : String
  summary : String
  widthPx : Nat := 640
  heightPx : Nat := 400
  /-- Steps replayed by the example binaries to produce their "after" screenshot. -/
  defaultSteps : List String := []
  /-- The tree the app shows after `steps`, starting from its initial state. -/
  build : Theme → List Step → (WidgetNode → Int → Int → IO (Option WidgetId)) → IO WidgetNode

/-- Wrap an `App` as a `Demo`. -/
def Demo.ofApp {σ : Type} (name summary : String) (app : App σ) (widthPx heightPx : Nat)
    (defaultSteps : List String := []) : Demo :=
  { name, summary, widthPx, heightPx, defaultSteps,
    build := fun theme steps hit => do
      let st ← app.replay theme steps hit
      return app.view theme st }

/-! ## Command line shared by `lean-ui-render` and the example binaries -/

/-- `--scale` accepts `1`, `1.5`, `2`, `1.25`, ...: the 120ths scale factor, rounded down. -/
def parseScale120 (s : String) : Option Nat :=
  match s.splitOn "." with
  | [w] => w.toNat?.map (· * 120)
  | [w, f] =>
    match w.toNat?, f.toNat? with
    | some w, some fn => some (w * 120 + (120 * fn) / (10 ^ f.length))
    | _, _ => none
  | _ => none

/-- Parsed command line. -/
structure Cli where
  scene : Option String := none
  out : Option String := none
  scale120 : Nat := 120
  width : Option Nat := none
  height : Option Nat := none
  light : Bool := false
  steps : Option String := none
  dumpTree : Bool := false
  dumpLayout : Bool := false
  list : Bool := false
  cpu : Bool := false
  help : Bool := false

/-- Parse the arguments; the error is a usage message. -/
def parseCli (args : List String) : Except String Cli :=
  let rec go (rem : List String) (c : Cli) : Except String Cli :=
    match rem with
    | [] => .ok c
    | "--scene" :: v :: rest => go rest { c with scene := some v }
    | "--out" :: v :: rest => go rest { c with out := some v }
    | "--scale" :: v :: rest =>
      match parseScale120 v with
      | some s =>
        if s < 30 then .error "--scale must be at least 0.25"
        else if s > 960 then .error "--scale must be at most 8"
        else go rest { c with scale120 := s }
      | none => .error s!"--scale expects a number such as 1, 1.5 or 2 (got '{v}')"
    | "--width" :: v :: rest =>
      match v.toNat? with
      | some n => if n == 0 || n > 16384 then .error "--width must be between 1 and 16384" else go rest { c with width := some n }
      | none => .error s!"--width expects a pixel count (got '{v}')"
    | "--height" :: v :: rest =>
      match v.toNat? with
      | some n => if n == 0 || n > 16384 then .error "--height must be between 1 and 16384" else go rest { c with height := some n }
      | none => .error s!"--height expects a pixel count (got '{v}')"
    | "--events" :: v :: rest => go rest { c with steps := some v }
    | "--light" :: rest => go rest { c with light := true }
    | "--dark" :: rest => go rest { c with light := false }
    | "--dump-tree" :: rest => go rest { c with dumpTree := true }
    | "--dump-layout" :: rest => go rest { c with dumpLayout := true }
    | "--list" :: rest => go rest { c with list := true }
    | "--cpu" :: rest => go rest { c with cpu := true }
    | ("--help" :: rest) | ("-h" :: rest) => go rest { c with help := true }
    | a :: _ => .error s!"unknown or incomplete argument '{a}' (try --help)"
  go args {}

def usage : String :=
  "\n".intercalate [
    "usage: lean-ui-render --scene <name> [--out <file.png>] [options]",
    "",
    "  --scene <name>      scene to render (see --list)",
    "  --out <file.png>    write the PNG here (omit to only dump JSON)",
    "  --scale <n>         device scale, e.g. 1, 1.5, 2 (default 1)",
    "  --width/--height N  logical window size in px (default: the scene's own size)",
    "  --light | --dark    colour theme (default dark)",
    "  --events <steps>    comma-separated scripted input replayed before rendering:",
    "                      click:<widget id>, click@<x>,<y> (logical px), text:<utf8>",
    "                      (a text step cannot contain a comma)",
    "  --dump-tree         print the widget tree as JSON",
    "  --dump-layout       print the computed layout (rects, hit regions, tab order) as JSON",
    "  --cpu               use the CPU reference rasteriser instead of Vulkan",
    "  --list              list the scenes"]

private def scaleLabel (s120 : Nat) : String :=
  let h := (s120 * 100) / 120
  if h % 10 == 0 then s!"{h / 100}.{h / 10 % 10}x" else s!"{h / 100}.{h / 10 % 10}{h % 10}x"

/-- Open the fonts, warning loudly when no sans face resolves: text would silently not be drawn. -/
def openFonts : IO KitFontBank := do
  let fonts ← KitFontBank.openDefault
  if fonts.sans.facePtr == 0 then
    IO.eprintln "warning: no usable sans-serif font found through fontconfig, so text will not render. \
      Install one (Ubuntu: sudo apt-get install fonts-dejavu-core fonts-ibm-plex; scripts/setup-ubuntu.sh does this)."
  return fonts

/-- Render `demo` as the command line describes. Returns the process exit code. -/
def renderDemo (demo : Demo) (cli : Cli) : IO UInt32 := do
  let steps ← match cli.steps with
    | none => pure []
    | some s =>
      match parseSteps s with
      | .ok v => pure v
      | .error e => do IO.eprintln e; return 2
  let theme := if cli.light then Theme.alabasterLight else Theme.obsidianDark
  let opts : Options := {
    widthPx := cli.width.getD demo.widthPx, heightPx := cli.height.getD demo.heightPx,
    scale120 := cli.scale120, theme, cpuOnly := cli.cpu }
  let fonts ← openFonts
  try
    let hit : WidgetNode → Int → Int → IO (Option WidgetId) := fun root x y => do
      let fr ← layoutFrame fonts freshAtlas opts root
      return hitAt fr x y
    let root ← demo.build theme steps hit
    let fr ← layoutFrame fonts freshAtlas opts root
    if cli.dumpTree then IO.println (treeJson 0 root)
    if cli.dumpLayout then
      IO.println (frameJson root fr)
    if let some out := cli.out then
      let backend ← writePng fr opts out
      IO.eprintln s!"lean-ui-render: wrote {out} ({fr.devW}x{fr.devH} px, {scaleLabel opts.scale120}, {backend})"
    return 0
  finally
    fonts.close

/-- Entry point shared by the `example-*` binaries: render the initial state and the state after
the demo's scripted steps into `--out <dir>` (default `example-out`). -/
def runExample (d : Demo) (args : List String) : IO UInt32 := do
  match parseCli args with
  | .error e =>
    IO.eprintln e
    IO.eprintln usage
    return 2
  | .ok cli =>
    if cli.help then
      IO.println usage
      return 0
    let dir := cli.out.getD "example-out"
    let steps := ",".intercalate d.defaultSteps
    let a ← renderDemo d { cli with out := some s!"{dir}/{d.name}_initial.png", steps := none }
    if a != 0 then return a
    renderDemo d { cli with out := some s!"{dir}/{d.name}_after.png", steps := some steps }

end LeanUI.Headless
