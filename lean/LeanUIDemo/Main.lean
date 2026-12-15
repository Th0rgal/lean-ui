import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Widgets.VirtualList
import LeanUI.Widgets.RichText
import LeanUI.Widgets.DiffViewer
import LeanUI.Widgets.MermaidSvg
import LeanUI.Widgets.Overlays
import LeanUI.Widgets.Composer
import LeanUI.FFI
import LeanUI.Wayland
import LeanUI.Text
import LeanUI.Vulkan
import LeanUI.VulkanPipeline
import LeanUI.Runtime
import LeanUIDemo.State
import LeanUIDemo.Chrome
import LeanUIDemo.Screens
/-!
# OrbDesktop.Main — Wave 3 Native Orb Desktop Shell Entry Point, 36-Golden Runner & Benchmark Harness

Integrates `OrbDesktop.State`, `OrbDesktop.Chrome`, and `OrbDesktop.Screens` with the native
Wayland + Vulkan 1.3 + HarfBuzz/FreeType runtime (`LeanUI.Runtime`) to support:
- `--headless-golden-all <out_dir>`: renders all 36 golden PNGs (`9 screens × 2 themes × 2 scales`)
  while verifying `0` redraws when quiescent (`framesRendered == 1`, `quiescentSkips >= 1`)
  for every single screen variant.
- `--headless-golden <out_path_or_dir>` with optional `--screen <id>`, `--dark`/`--light`, `--scale120 <120|240>`:
  renders a single screen PNG (or all 36 if `<out_path_or_dir>` has no `.png` suffix and `--screen` is omitted).
- `--bench <iterations>`: executes a deterministic layout + scene + rasterize + quiescent-skip
  benchmark loop and prints JSON metrics (`cold_ms`, `frame_p50_ms`, `frame_p99_ms`,
  `quiescent_skips`, `work_units`, `error_count`).
-/
namespace LeanUIDemo

open LeanUI
open LeanUI.Widgets

/-- Extended CLI configuration for `OrbDesktop.Main`. -/
structure DesktopCliConfig where
  runtimeCfg : Runtime.RuntimeConfig := {}
  headlessGoldenAllDir : Option System.FilePath := none
  /-- When `some`, `renderAll36Goldens` also writes a Vulkan 1.3 (`lavapipe`) offscreen readback of
  every CPU golden into this directory for the CPU-vs-GPU parity gate. -/
  gpuReadbackDir : Option System.FilePath := none
  screenOpt : Option ScreenId := none
  benchIterations : Option Nat := none
  liveWindow : Bool := false
  deriving Repr, Inhabited

/-- Parse `OrbDesktop` CLI arguments. -/
def parseDesktopArgs (args : List String) : DesktopCliConfig :=
  let rec loop (rem : List String) (cfg : DesktopCliConfig) : DesktopCliConfig :=
    match rem with
    | [] => cfg
    | "--live" :: rest =>
      loop rest { cfg with liveWindow := true, runtimeCfg := { cfg.runtimeCfg with headless := false } }
    | "--headless-golden-all" :: dir :: rest =>
      loop rest { cfg with headlessGoldenAllDir := some dir }
    | "--gpu-readback" :: dir :: rest =>
      loop rest { cfg with gpuReadbackDir := some dir }
    | "--headless-golden" :: path :: rest =>
      loop rest { cfg with runtimeCfg := { cfg.runtimeCfg with headlessGolden := some path } }
    | "--screen" :: scrStr :: rest =>
      loop rest { cfg with screenOpt := ScreenId.parse? scrStr }
    | "--bench" :: nStr :: rest =>
      loop rest { cfg with benchIterations := some (max 1 (nStr.toNat?.getD 20)) }
    | "--width" :: w :: rest =>
      loop rest { cfg with runtimeCfg := { cfg.runtimeCfg with width := w.toNat?.getD cfg.runtimeCfg.width } }
    | "--height" :: h :: rest =>
      loop rest { cfg with runtimeCfg := { cfg.runtimeCfg with height := h.toNat?.getD cfg.runtimeCfg.height } }
    | "--scale120" :: s :: rest =>
      loop rest { cfg with runtimeCfg := { cfg.runtimeCfg with scale120 := s.toNat?.getD cfg.runtimeCfg.scale120 } }
    | "--light" :: rest =>
      loop rest { cfg with runtimeCfg := { cfg.runtimeCfg with darkTheme := false } }
    | "--dark" :: rest =>
      loop rest { cfg with runtimeCfg := { cfg.runtimeCfg with darkTheme := true } }
    | "--frames" :: n :: rest =>
      loop rest { cfg with runtimeCfg := { cfg.runtimeCfg with maxFrames := n.toNat?.getD cfg.runtimeCfg.maxFrames } }
    | _ :: rest =>
      loop rest cfg
  loop args {}

/-- Shape a single-line or word-wrapped UTF-8 string into `List InlineRun` via `LeanUI.Text`
(updating `GlyphAtlasCache`), or synthesize deterministic fallback `InlineRun` advances when
running without a font face. -/
def shapeDesktopRuns (ac : Text.GlyphAtlasCache) (font : Text.FontHandle)
    (scale120 : Nat) (style : TextStyle) (text : String) (features : String := "") :
    IO (Text.GlyphAtlasCache × List InlineRun) := do
  if text.isEmpty then
    return (ac, [])
  let devSize64 : UInt32 := ((style.sizeSub * scale120 + scaleDen / 2) / scaleDen).toUInt32
  if font.facePtr != 0 then
    let cacheable := text.utf8ByteSize ≤ Text.maxShapeCacheBytes
    let rkey : Text.ResolvedRunKey := {
      fontId := font.fontId
      face := font.facePtr
      scale := scale120
      sizeSub := style.sizeSub
      text := text
      features := features
      producer := 1
    }
    if cacheable then
      if let some cachedRun := ac.resolvedMap.get? rkey then
        return ({ ac with shapeHits := ac.shapeHits + 1 }, [{ cachedRun with style := style }])
    -- W1-C / W9-4: bounded shaped-run LRU + O(1) `resolvedMap` memoization with `Array.push` accumulation.
    let (acCached, shaped) ← Text.shapeTextCached ac font devSize64 text features
    let mut curAc := acCached
    let mut glyphs : Array ShapedGlyph := Array.mkEmpty shaped.size
    let scDen : Int := scaleDen
    let scNum : Int := if scale120 == 0 then 120 else scale120
    for sg in shaped do
      let (ac', entry) ← Text.getOrRasterizeGlyph curAc font sg.glyphId devSize64 0
      curAc := ac'
      let advSubNat : SubPx := ((max 0 sg.xAdvance64 * scDen) / scNum).toNat
      let xOffSub : Int := (sg.xOffset64 * scDen) / scNum
      let yOffSub : Int := (sg.yOffset64 * scDen) / scNum
      let g : ShapedGlyph := {
        glyphId := sg.glyphId.toNat
        cluster := sg.cluster.toNat
        xAdvance := max (4 * subPerPx) advSubNat
        yAdvance := 0
        xOffset := xOffSub
        yOffset := yOffSub
        atlasSrc := entry.uv
        atlasPage := entry.page
        sizePx := (entry.uv.w.toNat, entry.uv.h.toNat)
        bearingPx := (entry.bearingX, entry.bearingY)
        isColor := entry.isColor
      }
      glyphs := glyphs.push g
    let run : InlineRun := {
      glyphs := glyphs.toList
      style := style
      allowBreakAfter := true
      hardBreakAfter := false
    }
    let nextAc :=
      if !cacheable then curAc
      else
        let baseMap :=
          if curAc.resolvedMap.size ≥ Text.maxResolvedRuns then ({} : Std.HashMap Text.ResolvedRunKey InlineRun)
          else curAc.resolvedMap
        { curAc with resolvedMap := baseMap.insert rkey run }
    return (nextAc, [run])
  else
    return (ac, [overlaySynthRun style text])

/-- Render one frame of `DesktopState` via `LeanUIDemo.buildDesktopScreen`, `Layout.layoutNode`,
`Scene.buildSceneFromLayout`, and HarfBuzz/FreeType glyph shaping (`shapeDesktopRuns` + `Text.layoutTextRun`). -/
def renderDesktopFrame (rt : Runtime.RuntimeState DesktopState) : IO Runtime.FrameView := do
  let st := rt.app
  let theme := st.theme
  let pal := theme.palette
  let sc := rt.wayland.scale120
  let (availW, availH) := rt.wayland.logicalSubSize

  let (ac1, hdrRuns) ←
    shapeDesktopRuns rt.atlas rt.primaryFont sc (Theme.headingText theme)
      st.screen.headerTitle
  let (ac2, codeRuns) ←
    shapeDesktopRuns ac1 rt.primaryFont sc (Theme.bodyText theme)
      "Turn #1 (builtin/smart) — Verified pure Lean 4 layout, KaTeX math, and unified diff:"
  let (ac3, delRuns) ←
    shapeDesktopRuns ac2 rt.primaryFont sc
      { (Theme.codeText theme) with color := pal.diffDelText }
      "- webkit_web_view_load_uri(wv, orb_dev_url);"
  let (ac4, addRuns) ←
    shapeDesktopRuns ac3 rt.primaryFont sc
      { (Theme.codeText theme) with color := pal.diffAddText }
      "+ buildDesktopScreen st availW availH shapedRuns"

  let shapedRuns : ShapedScreenRuns := {
    headerTitleRuns := hdrRuns
    codeSampleRuns := codeRuns
    diffDelRuns := delRuns
    diffAddRuns := addRuns
  }

  let widgetRoot := buildDesktopScreen st availW availH shapedRuns
  let layoutRoot := widgetRoot.toLayoutNode
  let rootBox := layoutNode sc rt.focus.owner pal.focusRing 0 0 availW availH layoutRoot
  let sceneOut := buildSceneFromLayout sc rt.focus theme widgetRoot rootBox

  let mut ac := ac4
  let mut prims := sceneOut.prims

  -- Exercise HarfBuzz/FreeType direct glyph emission for sidebar title & screen badge
  if rt.primaryFont.facePtr != 0 then
    let scaleLabel := if sc >= 240 then "2.0x HiDPI" else "1.0x"
    let themeLabel := if theme.isDark then "Dark" else "Light"
    let (ac5, _, sbGlyphs) ←
      Text.layoutTextRun ac rt.primaryFont (14 * subPerPx) sc
        (Int.ofNat (pxToSub 24)) (Int.ofNat (pxToSub 34))
        pal.textPrimary "Orb Desktop"
    let (ac6, _, hdrBadgeGlyphs) ←
      Text.layoutTextRun ac5 rt.primaryFont (12 * subPerPx) sc
        (Int.ofNat (availW - pxToSub 130)) (Int.ofNat (pxToSub 30))
        pal.textPrimary s!"{themeLabel} @ {scaleLabel}"
    ac := ac6
    prims := prims ++ sbGlyphs ++ hdrBadgeGlyphs

  -- Ensure focus ring primitive is emitted for the active focus owner
  if let some focusId := rt.focus.owner then
    let focusRectSub : Rect :=
      (sceneOut.hitRegionsSub.find? (·.1 == focusId)).map (·.2) |>.getD
        { x := Int.ofNat (pxToSub 280),
          y := Int.ofNat (availH - pxToSub 54),
          w := Int.ofNat (availW - pxToSub 300),
          h := Int.ofNat (pxToSub 44) }
    let focusRectDev := roundRect sc focusRectSub
    prims := prims.push (focusBorder true focusRectDev pal.focusRing)

  return (ac, pal.canvas, prims, sceneOut.hitRegionsSub, sceneOut.focusableOrder)

/-- One rendered desktop frame, kept so the GPU readback paints exactly what the CPU rasterizer did. -/
structure CapturedDesktopFrame where
  atlas : Text.GlyphAtlasCache
  clear : Color
  scene : Scene

/-- `renderDesktopFrame` plus a copy of the `(atlas, clear, scene)` it handed to the rasterizer. -/
def renderDesktopFrameCapture (sink : IO.Ref (Option CapturedDesktopFrame))
    (rt : Runtime.RuntimeState DesktopState) : IO Runtime.FrameView := do
  let view ← renderDesktopFrame rt
  let (ac, clear, scene, _, _) := view
  sink.set (some { atlas := ac, clear, scene })
  return view

/-- Render one `(ScreenId, isDark, scale120)` configuration to `outFile`, verifying that
Frame 1 renders (`framesRendered == 1`) and Frame 2 skips redraw when quiescent (`quiescentSkips >= 1`).
When `gpuOutFile?` is `some`, the exact Frame 1 scene is re-rendered through the shared
`Vk.OffscreenReadback` and written next to the CPU golden. -/
def renderSingleGoldenToFile (width height : Nat) (scr : ScreenId) (isDark : Bool) (scale120 : Nat)
    (outFile : System.FilePath) (rbRef : Option (IO.Ref Vk.VkOffscreenReadback) := none)
    (gpuOutFile? : Option System.FilePath := none) : IO Bool := do
  let cfg : Runtime.RuntimeConfig := {
    headlessGolden := some outFile
    width := width
    height := height
    scale120 := scale120
    darkTheme := isDark
    maxFrames := 2
  }
  let initSt := DesktopState.forScreen scr isDark scale120
  let rt0Raw ← Runtime.initRuntime cfg initSt
  let rt0 := { rt0Raw with focus := initSt.initialFocusState }
  -- Frame 1 renders the scene; Frame 2 must skip it entirely (quiescent).
  let sink ← IO.mkRef (none : Option CapturedDesktopFrame)
  let rt1 ← Runtime.stepFrame rt0 stepDesktopEvent (renderDesktopFrameCapture sink)
  let captured ← sink.get
  let rt ← Runtime.stepFrame rt1 stepDesktopEvent renderDesktopFrame
  if rt.framesRendered != 1 || rt.quiescentSkips < 1 then
    IO.eprintln s!"Quiescence check failed for {scr.goldenFileName isDark scale120}: frames={rt.framesRendered}, skips={rt.quiescentSkips}"
    Runtime.shutdownRuntime rt
    return false
  if let some parent := outFile.parent then
    IO.FS.createDirAll parent
  Vulkan.writeFramebufferPNG rt.vulkan outFile
  if let some gpuFile := gpuOutFile? then
    let some ref := rbRef
      | IO.eprintln "GPU readback requested without an offscreen context"; Runtime.shutdownRuntime rt; return false
    let some frame := captured
      | IO.eprintln s!"No rendered frame captured for {scr.goldenFileName isDark scale120}"; Runtime.shutdownRuntime rt; return false
    if let some parent := gpuFile.parent then
      IO.FS.createDirAll parent
    -- Exact Frame 1: the clear color, atlas and scene `Vulkan.renderFrame` just painted,
    -- at `rt.vulkan`'s device size, with the same `Prim.image` store.
    let (rb', res) ← Vk.renderOffscreenInstanced (← ref.get) rt.vulkan.width rt.vulkan.height
      frame.clear frame.atlas frame.scene (images := rt.vulkan.images)
    ref.set rb'
    match res with
    | .error e =>
      IO.eprintln s!"GPU readback failed for {scr.goldenFileName isDark scale120}: {e}"
      Runtime.shutdownRuntime rt
      return false
    | .ok gpuFb =>
      Vulkan.writeFramebufferPNG { rt.vulkan with framebuffer := gpuFb } gpuFile
  Runtime.shutdownRuntime rt
  return true

/-- Render all 36 canonical golden PNGs (`9 screens × 2 themes × 2 scales`) into `outDir`.
`gpuOutDir? = some dir` also renders each frame through one shared Vulkan 1.3 (`lavapipe`)
offscreen readback into `dir`, created once and destroyed in `finally`. -/
def renderAll36Goldens (width height : Nat) (outDir : System.FilePath)
    (gpuOutDir? : Option System.FilePath := none) : IO UInt32 := do
  IO.FS.createDirAll outDir
  match gpuOutDir? with
  | none =>
    renderAll36GoldensCpu width height outDir none none
  | some gpuDir =>
    IO.FS.createDirAll gpuDir
    match ← Vk.createOffscreenReadback false true with
    | .error e =>
      IO.eprintln s!"Vulkan/lavapipe offscreen readback init failed: {e}"
      return 1
    | .ok rb0 =>
      let rbRef ← IO.mkRef rb0
      try
        renderAll36GoldensCpu width height outDir (some rbRef) (some gpuDir)
      finally
        Vk.destroyOffscreenReadback (← rbRef.get)
where
  /-- CPU golden loop, optionally mirrored through the shared offscreen readback. -/
  renderAll36GoldensCpu (width height : Nat) (outDir : System.FilePath)
      (rbRef : Option (IO.Ref Vk.VkOffscreenReadback)) (gpuOutDir? : Option System.FilePath) :
      IO UInt32 := do
    let themes : List Bool := [true, false]
    let scales : List Nat := [120, 240]
    let mut count : Nat := 0
    for scr in ScreenId.all do
      for isDark in themes do
        for sc in scales do
          let fname := scr.goldenFileName isDark sc
          let fpath := outDir / fname
          let gpuFile? := gpuOutDir?.map fun d => d / fname
          let ok ← renderSingleGoldenToFile width height scr isDark sc fpath rbRef gpuFile?
          if !ok then
            return 1
          count := count + 1
    IO.println s!"Rendered {count}/36 golden PNGs to {outDir}"
    return 0

/-- Pack a `Scene` into `Array Vulkan.GpuPrimInstance` and stage the SSBO instance buffer
into native scratch memory (`Vulkan.stageInstances`) during GPU benchmark frames. -/
def packAndStageDesktopScene (ctx : Vulkan.VulkanContext) (vw vh : Nat) (scene : Scene) :
    IO (Array Vulkan.GpuPrimInstance) := do
  let fullClip : Rect := { x := 0, y := 0, w := (vw : Int), h := (vh : Int) }
  let mut clipStack : List Rect := [fullClip]
  let mut instances : Array Vulkan.GpuPrimInstance := Array.mkEmpty scene.size
  for prim in scene do
    let curClip := clipStack.head?.getD fullClip
    match prim with
    | .clipPush r =>
      clipStack := Vulkan.intersectRect curClip r :: clipStack
    | .clipPushRounded r _ =>
      clipStack := Vulkan.intersectRect curClip r :: clipStack
    | .clipPop =>
      if let _ :: tail := clipStack then
        clipStack := if tail.isEmpty then [fullClip] else tail
    | .quad r fill rad bw border =>
      let radii : Vulkan.CornerRadii := (rad, rad, rad, rad)
      instances := instances.push {
        dst := r, uv := { x := 0, y := 0, w := 0, h := 0 }, clip := curClip,
        radii, colorRGBA := fill, kind := 0, aux0 := bw.toUInt32, aux1 := 255
      }
      if bw > 0 then
        instances := instances.push {
          dst := r, uv := { x := 0, y := 0, w := 0, h := 0 }, clip := curClip,
          radii, colorRGBA := border, kind := 1, aux0 := bw.toUInt32, aux1 := 255
        }
    | .rrect r fill radii borders _ =>
      let (bt, _, _, _) := borders
      instances := instances.push {
        dst := r, uv := { x := 0, y := 0, w := 0, h := 0 }, clip := curClip,
        radii, colorRGBA := fill, kind := 0, aux0 := bt.toUInt32, aux1 := 255
      }
    | .linear r c0 c1 _ rad =>
      instances := instances.push {
        dst := r, uv := { x := 0, y := 0, w := 0, h := 0 }, clip := curClip,
        radii := (rad, rad, rad, rad), colorRGBA := c0, kind := 0, aux0 := c1, aux1 := 255
      }
    | .shadow r col rad blur =>
      let pad : Int := (blur * 2 : Int)
      let expanded : Rect := { x := r.x - pad, y := r.y - pad, w := r.w + 2 * pad, h := r.h + 2 * pad }
      instances := instances.push {
        dst := expanded, uv := { x := 0, y := 0, w := 0, h := 0 }, clip := curClip,
        radii := (rad, rad, rad, rad), colorRGBA := col, kind := 2, aux0 := blur.toUInt32, aux1 := 255
      }
    | .glyph src dst col isColor =>
      instances := instances.push {
        dst, uv := src, clip := curClip,
        radii := (0, 0, 0, 0), colorRGBA := col,
        kind := if isColor then 4 else 3, aux0 := 0, aux1 := 255
      }
    | .mask pageIdx src dst col =>
      instances := instances.push {
        dst, uv := src, clip := curClip,
        radii := (0, 0, 0, 0), colorRGBA := col,
        kind := 3, aux0 := pageIdx.toUInt32, aux1 := 255
      }
    | .image _ src dst rad =>
      instances := instances.push {
        dst, uv := src, clip := curClip,
        radii := (rad, rad, rad, rad), colorRGBA := 0xC8D2E6FF,
        kind := 5, aux0 := 0, aux1 := 255
      }
    | _ => pure ()
  let _ ← Vulkan.stageInstances ctx instances
  return instances

/-- Execute `--bench <iterations>` measuring cold init + Phase-2 `lowerScene` instanced batching
+ SSBO staging + a verified quiescent `0`-redraw skip. `work_units` is the iteration count;
`error_count` is `0` only when every frame and the quiescence check hold. -/
def runDesktopBench (width height : Nat) (iterations : Nat) : IO UInt32 := do
  let iters := max 1 iterations
  let tStartNs ← IO.monoNanosNow
  let wl ← Wayland.connectOrHeadless true width height 120
  let (bw, bh) := wl.deviceBufferSize
  let vk ← Vulkan.initVulkan 1 1
  let font ← Text.openFont 1 "sans-serif"
  let initSt := DesktopState.forScreen .missionTranscript true 120
  let initDmg : Damage := some { x := 0, y := 0, w := (bw : Int), h := (bh : Int) }
  let mut rt : Runtime.RuntimeState DesktopState := {
    app := initSt
    wayland := wl
    vulkan := { vk with width := bw, height := bh }
    atlas := { pageWidth := 512, pageHeight := 512, pad := 1 }
    primaryFont := font
    focus := initSt.initialFocusState
    windowFocused := true
    damage := initDmg
  }
  let mut errorCount : Nat := 0
  let mut totalRawDraws : Nat := 0
  let mut totalCoalescedBatches : Nat := 0
  let mut quiescentCheckOk := true
  -- Frame 0 cold start: layout, Phase-2 instanced lower, and SSBO staging.
  let (ac0, _, scene0, regions0, _) ← renderDesktopFrame rt
  let lowered0 := Vk.lowerScene bw bh scene0
  totalRawDraws := totalRawDraws + lowered0.rawDrawCount
  totalCoalescedBatches := totalCoalescedBatches + lowered0.coalescedBatchCount
  if scene0.size == 0 || lowered0.coalescedBatchCount > lowered0.rawDrawCount then
    errorCount := errorCount + 1
  let _ ← packAndStageDesktopScene rt.vulkan width height scene0
  rt := { rt with atlas := ac0, hitRegions := regions0, damage := none, framesRendered := 1 }
  let framesAfterCold := rt.framesRendered
  rt ← Runtime.stepFrame rt stepDesktopEvent renderDesktopFrame
  if rt.framesRendered != framesAfterCold || rt.quiescentSkips < 1 then
    quiescentCheckOk := false
    errorCount := errorCount + 1
  let tFirstFrameNs ← IO.monoNanosNow
  let coldUs : Nat := (tFirstFrameNs - tStartNs) / 1000

  let mut frameTimesUs : Array Nat := #[]
  for idx in [0:iters] do
    let scr := ScreenId.all[idx % ScreenId.all.length]?.getD .missionTranscript
    let nextSt := DesktopState.forScreen scr (idx % 2 == 0) 120
    rt := (rt.markFullDamage)
    rt := { rt with app := nextSt, focus := nextSt.initialFocusState }
    let f0 ← IO.monoNanosNow
    let (wl1, evs) ← Wayland.pumpEvents rt.wayland
    rt := { rt with wayland := wl1 }
    for ev in evs do
      rt := rt.stepEvent stepDesktopEvent ev
    if needsRedraw rt.damage then
      let (ac', _, scene', regions', _) ← renderDesktopFrame rt
      let lowered := Vk.lowerScene bw bh scene'
      totalRawDraws := totalRawDraws + lowered.rawDrawCount
      totalCoalescedBatches := totalCoalescedBatches + lowered.coalescedBatchCount
      if scene'.size == 0 || lowered.coalescedBatchCount > lowered.rawDrawCount then
        errorCount := errorCount + 1
      let _ ← packAndStageDesktopScene rt.vulkan bw bh scene'
      -- Keep the shaped-run LRU and glyph atlas alive across frames so hot runs hit the cache.
      rt := {
        rt with
        atlas := ac'
        hitRegions := regions'
        damage := none
        framesRendered := rt.framesRendered + 1
      }
    else
      errorCount := errorCount + 1
    let f1 ← IO.monoNanosNow
    frameTimesUs := frameTimesUs.push ((f1 - f0) / 1000)
    let framesBeforeSkip := rt.framesRendered
    rt ← Runtime.stepFrame rt stepDesktopEvent renderDesktopFrame
    if rt.framesRendered != framesBeforeSkip then
      quiescentCheckOk := false
      errorCount := errorCount + 1

  Runtime.shutdownRuntime rt
  if !quiescentCheckOk then
    errorCount := errorCount + 1
  let sorted := frameTimesUs.qsort (· < ·)
  let p50Us := sorted[sorted.size / 2]?.getD 0
  let p99Idx := ((sorted.size * 99) / 100)
  let p99Us := sorted[min p99Idx (sorted.size - 1)]?.getD 0
  let millis := fun (micros : Nat) =>
    let hundredths := (micros % 1000) / 10
    let padding := if hundredths < 10 then "0" else ""
    s!"{micros / 1000}.{padding}{hundredths}"
  IO.println s!"\{\"cold_ms\": {millis coldUs}, \"frame_p50_ms\": {millis p50Us}, \"frame_p99_ms\": {millis p99Us}, \"frames_rendered\": {rt.framesRendered}, \"quiescent_skips\": {rt.quiescentSkips}, \"work_units\": {iters}, \"error_count\": {errorCount}, \"raw_draws\": {totalRawDraws}, \"coalesced_batches\": {totalCoalescedBatches}}"
  return (if errorCount == 0 then 0 else 1)

/-- Main entry point for `OrbDesktop`. -/
def main (args : List String) : IO UInt32 := do
  let dcfg := parseDesktopArgs args
  let rcfg := dcfg.runtimeCfg
  if let some iters := dcfg.benchIterations then
    return (← runDesktopBench rcfg.width rcfg.height iters)
  if let some allDir := dcfg.headlessGoldenAllDir then
    return (← renderAll36Goldens rcfg.width rcfg.height allDir dcfg.gpuReadbackDir)
  if let some outPath := rcfg.headlessGolden then
    let pathStr := outPath.toString
    if dcfg.screenOpt.isNone && !pathStr.endsWith ".png" then
      return (← renderAll36Goldens rcfg.width rcfg.height outPath dcfg.gpuReadbackDir)
    let scr := dcfg.screenOpt.getD .missionTranscript
    let ok ← renderSingleGoldenToFile rcfg.width rcfg.height scr rcfg.darkTheme rcfg.scale120 outPath
    return (if ok then 0 else 1)
  if dcfg.liveWindow then
    let scr := dcfg.screenOpt.getD .missionTranscript
    let initSt := DesktopState.forScreen scr rcfg.darkTheme rcfg.scale120
    let rt0Raw ← Runtime.openWindowRuntime { rcfg with headless := false, headlessGolden := none } "org.leanui.orbdesktop" initSt
    let rt0 := { rt0Raw with focus := initSt.initialFocusState }
    let rtEnd ← Runtime.runWindow rt0
      (fun _ st ev => stepDesktopEvent st ev)
      (fun rt => do return (← renderDesktopFrame rt, []))
      (focusTraps := fun st => st.initialFocusState.traps)
    Runtime.shutdownRuntime rtEnd
    return 0
  -- Default interactive / headless 2-frame verification pass
  let scr := dcfg.screenOpt.getD .missionTranscript
  let initSt := DesktopState.forScreen scr rcfg.darkTheme rcfg.scale120
  let rt0Raw ← Runtime.initRuntime { rcfg with headlessGolden := some (System.FilePath.mk "/tmp/opencode/orb_default.png") } initSt
  let rt0 := { rt0Raw with focus := initSt.initialFocusState }
  let mut rt ← Runtime.stepFrame rt0 stepDesktopEvent renderDesktopFrame
  let extraFrames := max 1 (if rcfg.maxFrames > 1 then rcfg.maxFrames - 1 else 1)
  for _ in [0:extraFrames] do
    if rt.running then
      rt ← Runtime.stepFrame rt stepDesktopEvent renderDesktopFrame
  if rt.framesRendered != 1 || rt.quiescentSkips < 1 then
    Runtime.shutdownRuntime rt
    return 1
  Runtime.shutdownRuntime rt
  return 0

end LeanUIDemo

/-- Top-level C `main` entry point when linking `OrbDesktop/Main.lean` as the executable root. -/
def main (args : List String) : IO UInt32 :=
  LeanUIDemo.main args
