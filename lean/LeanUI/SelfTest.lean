import LeanUI.Defs
import LeanUI.FFI
import LeanUI.Json
import LeanUI.WebView
import LeanUI.Text
import LeanUI.V2Defs
import LeanUI.Vulkan
import LeanUI.Runtime
import LeanUI.Widgets.Composer
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.CommandPalette
/-!
# LeanUI.SelfTest — headless `Prim.image` and DMA-BUF import self-test (`lean-ui-selftest`)

CPU texels land exactly at 1:1, rounded corners and clips cut them, slot 0 only, a missing image
keeps the placeholder, and the Vulkan offscreen readback matches the CPU frame (within 2 levels
where SDF edges are involved). Then, when the device imports DMA-BUFs (lavapipe does, for a LINEAR
memfd), the GPU draws imported buffers with no CPU pixels exactly as the CPU draws the same bytes.

Without a Vulkan device the GPU half is skipped, unless `LEANUI_REQUIRE_GPU=1`.
Exit code 0 = pass.
-/
namespace LeanUI.SelfTest

open LeanUI

/-- One pump, same coordinates and direction, late source announcements, and a final
source-only update. Only the two consecutive finger frames should merge. -/
def mixedScrollSelfTest : IO Unit := do
  let ptr (opcode : UInt32) (args : Array Wayland.WlWireArg) : Wayland.WlWireEvent :=
    { tag := Wayland.tagPointer, proxy := 0, opcode, args }
  let frame (ms src : UInt32) (delta : Int) :=
    #[ptr 4 #[.uint ms, .uint 0, .fixed delta], ptr 6 #[.uint src], ptr 5 #[]]
  let wire := frame 10 0 4 ++ frame 11 1 8 ++ frame 12 1 12 ++ frame 13 0 16 ++ #[ptr 6 #[.uint 2]]
  let (wl, runs) ← Wayland.translateEventRuns {} wire 14
  let rt : Runtime.RuntimeState (Array (UInt32 × Int)) := { app := #[], wayland := wl }
  let result := Runtime.applyEventRuns rt (Runtime.coalesceEventRuns runs) fun st seen ev =>
    match ev with
    | .scroll _ _ _ dy => (seen.push (st.wayland.axisSource, dy), none)
    | _ => (seen, none)
  unless result.app == #[(0, 1), (1, 5), (0, 4)] && result.wayland.axisSource == 2 do
    throw <| IO.userError s!"mixed scroll: {result.app}, final source {result.wayland.axisSource}"

def hoverDamageSelfTest : IO Unit := do
  let rt : Runtime.RuntimeState Unit := {
    app := ()
    wayland := { scale120 := 120 }
    hitRegions := [(1, ⟨0, 0, 128, 128⟩), (2, ⟨256, 0, 128, 128⟩)] }
  let noAppDamage := fun (_ : Unit) (_ : Event) => ((), none)
  let entered := rt.stepEvent noAppDamage (.pointerMove 0 0)
  let cleanFirst := { entered with damage := none }
  let repeated := cleanFirst.stepEvent noAppDamage (.pointerMove 64 0)
  let switched := repeated.stepEvent noAppDamage (.pointerMove 256 0)
  let left := { switched with damage := none }.stepEvent noAppDamage .pointerLeave
  unless entered.hoveredEntity == some 1 && entered.damage.covers 0 0 &&
      repeated.hoveredEntity == some 1 && !needsRedraw repeated.damage &&
      switched.hoveredEntity == some 2 && switched.damage.covers 0 0 && switched.damage.covers 4 0 &&
      left.hoveredEntity.isNone && left.damage.covers 4 0 && !left.damage.covers 0 0 do
    throw (IO.userError "hover damage: expected scoped enter, idle, switch, and leave")
  IO.println "lean-ui self-test: scoped hover damage and same-entity quiescence"

def runtimeLifecycleSelfTest : IO Unit := do
  -- 1. Focus loss mid-press must clear `pressedEntity` so returning and releasing never ghost-activates.
  let rt0 : Runtime.RuntimeState (Array EntityId) := {
    app := #[]
    wayland := { scale120 := 192 }
    hitRegions := [(42, ⟨10 * 64, 10 * 64, 80 * 64, 30 * 64⟩)]
    focusableOrder := [42] }
  let onEv := fun (seen : Array EntityId) (ev : Event) =>
    match ev with
    | .activate id => (seen.push id, none)
    | _ => (seen, none)
  let pressed := rt0.stepEvent onEv (.pointerButton (20 * 64) (20 * 64) 0x110 true)
  let blurred := pressed.stepEvent onEv (.windowFocus false)
  let refocused := blurred.stepEvent onEv (.windowFocus true)
  let released := refocused.stepEvent onEv (.pointerButton (20 * 64) (20 * 64) 0x110 false)
  unless pressed.pressedEntity == some 42 && blurred.pressedEntity.isNone && released.app.isEmpty do
    throw (IO.userError s!"focus loss mid-press fired ghost activation: {released.app}")
  -- 2. Scale hot-switch (`1.6x -> 2.0x`) clears active scrollbar drag geometry.
  let some dragGeom := scrollbarGeometry ⟨0, 0, 612 * 64, 400 * 64⟩ (1000 * 64) 0
    | throw (IO.userError "expected scrollbar geometry")
  let dragging := { rt0 with
    activeScrollbarDrag := some { regionId := 9, grabOffsetSub := 10, lastPy := 10, geom := dragGeom } }
  let rescaled := dragging.stepEvent onEv (.scale 240)
  unless rescaled.activeScrollbarDrag.isNone && rescaled.wayland.scale120 == 240 do
    throw (IO.userError "scale hot-switch failed to clear activeScrollbarDrag")
  -- 3. Native focused text inputs resolve a non-empty surface-local logical IME cursor rectangle.
  let caret := resolveImeCaretRect Runtime.externalTextOwner (some 5001) none
    [(5001, ⟨240 * 64, 720 * 64, 600 * 64, 42 * 64⟩)]
  unless caret == some ⟨240, 720, 600, 42⟩ do
    throw (IO.userError s!"native IME cursor rect mismatch: {reprStr caret}")
  IO.println "lean-ui self-test: focus-loss press reset, scale drag reset, and native IME cursor rect"

def wordMotionAndSelectionSelfTest : IO Unit := do
  -- 1. Word motion & word deletion (`Ctrl+Left`, `Ctrl+Shift+Left`, `Ctrl+Backspace`, `Ctrl+W`, `Ctrl+Delete`)
  let b0 : Widgets.ComposerBuffer := { text := "alpha beta_2 -> gamma\ndelta", cursorOffset := 27 }
  let some b1 := b0.editKey? 0xff51 2 -- Ctrl+Left -> start of "delta" (22)
    | throw (IO.userError "Ctrl+Left failed")
  unless b1.cursorOffset == 22 do throw (IO.userError s!"Ctrl+Left expected 22, got {b1.cursorOffset}")
  let some b2 := b1.editKey? 0xff51 2 -- Ctrl+Left across '\n' -> 21
    | throw (IO.userError "Ctrl+Left across newline failed")
  unless b2.cursorOffset == 21 do throw (IO.userError s!"Ctrl+Left newline expected 21, got {b2.cursorOffset}")
  let some b3 := b2.editKey? 0xff51 3 -- Ctrl+Shift+Left selects "gamma" (16..21)
    | throw (IO.userError "Ctrl+Shift+Left failed")
  unless b3.selectedText == "gamma" do
    throw (IO.userError s!"Ctrl+Shift+Left selectedText mismatch: {reprStr b3.selectedText}")
  -- 2. `surroundingUtf8` reports distinct `(cursorByte, anchorByte)` on active selection
  let (_, curB, ancB) := b3.surroundingUtf8
  unless curB == 16 && ancB == 21 do
    throw (IO.userError s!"surroundingUtf8 selection bytes mismatch: {(curB, ancB)}")
  -- 3. `insertNewline` replaces active selection cleanly and clears `selectionAnchor`
  let b4 := b3.insertNewline
  unless b4.text == "alpha beta_2 -> \n\ndelta" && !b4.hasSelection do
    throw (IO.userError s!"insertNewline failed to replace selection: {reprStr b4.text}")
  -- 4. CapsLock (`0x10`) never disables Backspace or arrow navigation
  let some b5 := ({ text := "hello", cursorOffset := 5 } : Widgets.ComposerBuffer).editKey? 0xff08 0x10
    | throw (IO.userError "CapsLock blocked Backspace")
  unless b5.text == "hell" do throw (IO.userError s!"CapsLock Backspace got {reprStr b5.text}")
  -- 5. `InlineRenameState` & `CommandPalette` `Ctrl+Backspace` delete one word (not entire text)
  let ir0 := Kit.SidebarTree.InlineRenameState.start "id" "my-project-note.md"
  let ir1 := { ir0 with selectAll := false, cursor := 18 }
  match ir1.onKey 0xff08 2 with
  | .editing ir2 =>
    unless ir2.text == "my-project-note." && ir2.cursor == 16 do
      throw (IO.userError s!"InlineRename Ctrl+Backspace wiped filename: {reprStr ir2.text}")
  | _ => throw (IO.userError "InlineRename Ctrl+Backspace unexpected outcome")
  let cp0 : Kit.CommandPalette.PaletteState := { isOpen := true, query := "open recent file" }
  let (cp1, _, _) := cp0.onKey #[] 0xff08 2
  unless cp1.query == "open recent " do
    throw (IO.userError s!"CommandPalette Ctrl+Backspace wiped query: {reprStr cp1.query}")
  -- 6. Quorum Q5-5 & Q5-6: IME commit replaces active selection; NBSP `U+00A0` acts as word boundary
  let imeSel := ({ text := "a界z", cursorOffset := 2, selectionAnchor := some 1 } : Widgets.ComposerBuffer)
  let imeRes := imeSel.applyImeBatchReplacingSelection 0 0 "é" ""
  unless imeRes.text == "aéz" && !imeRes.hasSelection && imeRes.surroundingUtf8 == ("aéz", 3, 3) do
    throw (IO.userError s!"applyImeBatchReplacingSelection failed: {reprStr imeRes.text}")
  let some nbspRes := ({ text := "foo\u00A0bar", cursorOffset := 7 } : Widgets.ComposerBuffer).editKey? 0xff08 2
    | throw (IO.userError "Ctrl+Backspace on NBSP failed")
  unless nbspRes.text == "foo\u00A0" do
    throw (IO.userError s!"NBSP merged words on Ctrl+Backspace: {reprStr nbspRes.text}")
  IO.println "lean-ui self-test: word motion, CapsLock hygiene, selection-aware insertNewline & surroundingUtf8"

/-- Compare every intermediate recency ordering and lookup to the existing list model.
The short hash space also exercises collisions and replacing a value at an existing hash. -/
def indexedLruSelfTest : IO Unit := do
  let hashKey := fun (n : Nat) => (n % 11).toUInt64
  for cap in [0, 1, 2, 8, 1024, 4096] do
    let mut model : LeanUI.V2.LruCache Nat := { cap }
    let mut actual : IndexedLru Nat := { cap }
    for i in [:256] do
      let k := (i * 7 + i / 3) % 31
      if i % 4 == 0 then
        model := model.touch hashKey k
        actual := actual.touch hashKey k
      else
        model := model.insert hashKey k i
        actual := actual.insert hashKey k i
      unless actual.entries == model.entries do
        throw <| IO.userError s!"LRU order differs at cap {cap}, step {i}"
      for j in [:13] do
        unless actual.lookup hashKey j == model.lookup hashKey j do
          throw <| IO.userError s!"LRU lookup differs at cap {cap}, step {i}, key {j}"
    let smaller := cap / 2
    let shrunk := ({ actual with cap := smaller }).insert hashKey 7 42
    let expected := ({ model with cap := smaller }).insert hashKey 7 42
    unless shrunk.entries == expected.entries do
      throw <| IO.userError s!"LRU shrink differs at cap {smaller}"

/-- `Prim.image`: CPU texels land exactly at 1:1,
    rounded corners and clips cut them, slot 0 only, a missing image keeps the placeholder, and the
    Vulkan readback matches the CPU frame within 2 levels, including a 1200×1000 image larger than
    the 4 MiB staging buffer and a re-upload after a generation change. -/
def imageTextureSelfTest : IO Unit := do
  let check (cond : Bool) (msg : String) : IO Unit := do
    unless cond do throw (IO.userError s!"image texture: {msg}")
  let mkImage (w h gen : Nat) (tint : Nat) : RasterImage := Id.run do
    let mut px := ByteArray.emptyWithCapacity (w * h * 4)
    for y in [:h] do
      for x in [:w] do
        -- Premultiplied: the lower-right quarter is half transparent.
        let a := if x ≥ w / 2 && y ≥ h / 2 then 128 else 255
        let c (v : Nat) : UInt8 := ((v % 256) * a / 255).toUInt8
        px := px.push (c (x * 4 + tint)) |>.push (c (y * 5)) |>.push (c (128 + tint)) |>.push a.toUInt8
    return { width := w, height := h, rgba := px, generation := gen }
  let pxAt (fb : ByteArray) (w x y : Nat) : UInt8 × UInt8 × UInt8 × UInt8 :=
    let i := (y * w + x) * 4
    (fb.get! i, fb.get! (i + 1), fb.get! (i + 2), fb.get! (i + 3))
  let texel (img : RasterImage) (x y : Nat) := pxAt img.rgba img.width x y
  let (vw, vh) := (200, 140)
  let atlas : Text.GlyphAtlasCache := { pageWidth := 1024, pageHeight := 1024, pad := 1 }
  let scene (gen : Nat) : Scene := #[
    .quad ⟨0, 0, 200, 140⟩ 0x203040FF 0 0 0,
    .image 0 ⟨0, 0, 0, 0⟩ ⟨10, 10, 64, 48⟩ 8 gen,
    .image 0 ⟨16, 8, 32, 24⟩ ⟨90, 10, 64, 48⟩ 6 gen,
    .clipPush ⟨20, 80, 30, 30⟩,
    .image 0 ⟨0, 0, 0, 0⟩ ⟨10, 70, 64, 48⟩ 0 gen,
    .clipPop,
    .image 1 ⟨0, 0, 0, 0⟩ ⟨120, 80, 40, 40⟩ 0 gen]
  let img1 := mkImage 64 48 1 0
  let (fb, _) := Vulkan.rasterizeScene vw vh 0 atlas (scene 1) #[img1]
  check (pxAt fb vw (10 + 20) (10 + 20) == texel img1 20 20) "1:1 texel"
  check (pxAt fb vw 10 10 == (0x20, 0x30, 0x40, 0xFF)) "rounded corner keeps the background"
  check (pxAt fb vw 15 90 == (0x20, 0x30, 0x40, 0xFF)) "clip cuts the image"
  check (pxAt fb vw 25 85 == texel img1 15 15) "inside the clip"
  check (pxAt fb vw 130 90 == (0xC8, 0xD2, 0xE6, 0xFF)) "slot 1 keeps the placeholder"
  let (fbNone, _) := Vulkan.rasterizeScene vw vh 0 atlas (scene 1)
  check (pxAt fbNone vw 40 30 == (0xC8, 0xD2, 0xE6, 0xFF)) "no image keeps the placeholder"
  -- Large image: only its top-left corner is shown, 1:1.
  let big := mkImage 1200 1000 3 40
  let bigScene : Scene := #[.image 0 ⟨1100, 900, 100, 100⟩ ⟨50, 20, 100, 100⟩ 0 3]
  let (fbBig, _) := Vulkan.rasterizeScene vw vh 0 atlas bigScene #[big]
  check (pxAt fbBig vw 60 30 == texel big 1110 910) "large image texel"
  check (pxAt (Vulkan.rasterizeScene vw vh 0 atlas #[.image 0 ⟨500, 500, 10, 10⟩ ⟨10, 10, 20, 20⟩ 0 1] #[img1]).1 vw 15 15
    == (0xC8, 0xD2, 0xE6, 0xFF)) "a source outside the image draws the placeholder"
  -- Glyph-atlas copies and the image upload share the staging buffer in one command buffer.
  let maskPage (salt : Nat) : Text.AtlasPageBuffer := Id.run do
    let mut px := ByteArray.emptyWithCapacity (64 * 64 * 4)
    for i in [:64 * 64] do px := px.push 255 |>.push 255 |>.push 255 |>.push ((i * 7 + salt) % 256).toUInt8
    return { atlas := { width := 64, height := 64 }, rgba := px }
  let maskAtlas (gen : UInt64) : Text.GlyphAtlasCache :=
    { atlas with pages := #[maskPage gen.toNat], generation := gen }
  let withMask (sc : Scene) : Scene := sc.push (.mask 0 ⟨0, 0, 64, 64⟩ ⟨130, 70, 64, 64⟩ 0xFFFFFFFF)
  -- Nearest sampling at non-integer scales (3:2 up, 2:3 down) on a high-contrast gradient, a
  -- source with a negative origin (clipped to the image), and one outside it (placeholder).
  let scaled : Scene := #[.image 0 ⟨0, 0, 64, 48⟩ ⟨5, 5, 96, 72⟩ 0 1, .image 0 ⟨0, 0, 64, 48⟩ ⟨110, 5, 43, 32⟩ 4 1,
    .image 0 ⟨-10, -6, 40, 30⟩ ⟨5, 90, 45, 33⟩ 3 1, .image 0 ⟨500, 500, 10, 10⟩ ⟨160, 90, 20, 20⟩ 0 1]
  -- A scale beyond the shader's 32-bit sampling arithmetic draws the placeholder on both paths
  -- (16384 texels enlarged 8× and clipped, `RasterImage.scaleFits`).
  let wide : RasterImage := { width := 16384, height := 1, rgba := ByteArray.mk (Array.replicate (16384 * 4) 200), generation := 9 }
  let tooWide : Scene := #[.image 0 ⟨0, 0, 0, 0⟩ ⟨-65536, 10, 131072, 20⟩ 0 9]
  -- Destinations the GPU cannot compute exactly in float32 (`RasterImage.dstFits`, 2^22) are drawn
  -- by neither renderer: edges past the bound (float rounding growing or shrinking the quad, on
  -- both axes) and dimensions past it straddling zero.
  let farLeft : Scene := #[.image 0 ⟨2, 0, 2, 1⟩ ⟨-536870890, 30, 536870911, 20⟩ 0 1,
    .image 0 ⟨2, 0, 2, 1⟩ ⟨-536870910, 60, 536870911, 20⟩ 0 1,
    .image 0 ⟨0, 2, 1, 2⟩ ⟨100, -536870910, 20, 536870911⟩ 0 1,
    .image 0 ⟨0, 2, 1, 2⟩ ⟨130, -536870890, 20, 536870911⟩ 0 1,
    .image 0 ⟨0, 0, 1, 1⟩ ⟨-16777216, 90, 16777217, 20⟩ 0 1,
    .image 0 ⟨0, 0, 1, 1⟩ ⟨160, -16777216, 20, 16777217⟩ 0 1]
  let (farFb, _) := Vulkan.rasterizeScene vw vh 0 atlas farLeft #[mkImage 4 4 1 0]
  check ([(0, 40), (0, 70), (105, 0), (135, 0), (0, 100), (165, 0)].all fun (x, y) => pxAt farFb vw x y == (0, 0, 0, 0))
    "a destination beyond float32's exact range is not drawn"
  -- Huge destinations inside it are drawn, exactly and by both.
  let bigDst : Scene := #[.image 0 ⟨0, 0, 64, 48⟩ ⟨-4000000, 60, 4000040, 30⟩ 0 1,
    .image 0 ⟨0, 0, 64, 48⟩ ⟨150, -4000000, 30, 4000040⟩ 0 1]
  let (bigFb, _) := Vulkan.rasterizeScene vw vh 0 atlas bigDst #[img1]
  check (pxAt bigFb vw 20 70 == texel img1 63 ((2 * 10 + 1) * 48 / 60)
      && pxAt bigFb vw 160 20 == texel img1 ((2 * 10 + 1) * 64 / 60) 47)
    "huge destinations inside the bound are drawn with the right texels"
  -- Odd sizes with radii (both SDF branches), and a radius past the SDF's integer range, clamped to
  -- `RasterImage.maxRadius` by both renderers: the corner stays transparent.
  let rounded : Scene := #[.image 0 ⟨0, 0, 0, 0⟩ ⟨3, 4, 63, 47⟩ 9 1, .image 0 ⟨5, 3, 31, 17⟩ ⟨70, 2, 101, 33⟩ 40 1,
    .image 0 ⟨0, 0, 64, 48⟩ ⟨20, 60, 45, 45⟩ 22 1]
  let hugeRadius : Scene := #[.image 0 ⟨0, 0, 1, 1⟩ ⟨0, 0, 10002, 10002⟩ 5000 1]
  -- A partially covered corner pixel at the largest radius: the fourth-power SDF branch needs an
  -- exact integer square root of a ~2^60 sum.
  let maxRadiusEdge : Scene := #[.image 0 ⟨0, 0, 1, 1⟩ ⟨-1617, 0, 10002, 10002⟩ 2048 1]
  -- A circle cap whose exact root (4160) float32 squares confuse with 4161: pixel (211, 4) of a
  -- 520×520 destination with radius 260, shifted 100 px left, half covered by both renderers.
  let circleCap : Scene := #[.image 0 ⟨0, 0, 1, 1⟩ ⟨-100, 0, 520, 520⟩ 260 1]
  check (pxAt (Vulkan.rasterizeScene vw vh 0 atlas hugeRadius #[img1]).1 vw 0 0 == (0, 0, 0, 0))
    "a huge radius leaves the corner transparent"
  -- An image inside nested opacity layers under a clip with a non-zero origin.
  let clippedDisjoint : Scene := #[.quad ⟨0, 0, 200, 140⟩ 0x203040FF 0 0 0, .clipPush ⟨10, 10, 30, 40⟩, .quad ⟨10, 10, 80, 40⟩ 0xE05D5DFF 0 0 0, .clipPop, .quad ⟨120, 10, 40, 40⟩ 0x199E70FF 0 0 0]
  let layered : Scene := #[.quad ⟨0, 0, 200, 140⟩ 0x203040FF 0 0 0, .clipPush ⟨30, 20, 100, 80⟩,
    .layerPush 200, .layerPush 180, .image 0 ⟨0, 0, 0, 0⟩ ⟨40, 30, 64, 48⟩ 6 1, .layerPop, .layerPop, .clipPop]
  check (pxAt (Vulkan.rasterizeScene vw vh 0 atlas tooWide #[wide]).1 vw 0 15 == (0xC8, 0xD2, 0xE6, 0xFF))
    "an enlargement beyond 32-bit sampling draws the placeholder"
  -- Incremental atlas upload (dirty rects, same generation) together with a new image.
  let editedPage : Text.AtlasPageBuffer := Id.run do
    let base := maskPage 2
    let mut px := base.rgba
    for y in [8 : 24] do
      for x in [8 : 32] do px := px.set! ((y * 64 + x) * 4 + 3) ((x * 11 + y * 3) % 256).toUInt8
    return { base with rgba := px }
  let maskAtlasDirty : Text.GlyphAtlasCache :=
    { maskAtlas 2 with pages := #[editedPage], gpuDirtyRects := #[(0, ⟨8, 8, 24, 16⟩)] }
  if let .ok rb0 ← Vk.createOffscreenReadback false true then
    let rbRef ← IO.mkRef rb0
    try
      for (label, ac, sc, imgs) in [("frame", atlas, scene 1, #[img1]), ("new generation", atlas, scene 2, #[mkImage 64 48 2 60]),
          ("large", atlas, bigScene, #[big]), ("none", atlas, scene 1, #[]),
          ("atlas + image", maskAtlas 1, withMask (scene 3), #[mkImage 64 48 3 20]),
          ("dirty atlas + new image", maskAtlas 2, withMask (scene 4), #[mkImage 64 48 4 90]),
          ("incremental atlas + new image", maskAtlasDirty, withMask (scene 5), #[mkImage 64 48 5 110]),
          ("non-integer scales and clipped sources", atlas, scaled, #[img1]),
          ("scale beyond 32-bit sampling", atlas, tooWide, #[wide]),
          ("destinations beyond float32's exact range", atlas, farLeft, #[mkImage 4 4 1 0]),
          ("huge destinations inside it", atlas, bigDst, #[img1]),
          ("nested opacity layers under a clip", atlas, layered, #[img1]),
          ("odd sizes with radii", atlas, rounded, #[img1]),
          ("radius past the SDF's integer range", atlas, hugeRadius, #[img1]),
          ("partial coverage at the largest radius", atlas, maxRadiusEdge, #[mkImage 1 1 1 0]),
          ("circle cap at an inexact float32 square", atlas, circleCap, #[mkImage 1 1 1 0]),
          ("clipped disjoint adjacent quads", atlas, clippedDisjoint, #[])] do
        let (cpuFb, _) := Vulkan.rasterizeScene vw vh 0 ac sc imgs
        let (rb', res) ← Vk.renderOffscreenInstanced (← rbRef.get) vw vh 0 ac sc (images := imgs)
        rbRef.set rb'
        match res with
        | .error e => throw (IO.userError s!"image texture: GPU readback failed ({label}): {e}")
        | .ok gpuFb =>
          let mut maxD := 0
          for i in [:min cpuFb.size gpuFb.size] do
            let x := (cpuFb.get! i).toNat
            let y := (gpuFb.get! i).toNat
            maxD := max maxD (if x ≥ y then x - y else y - x)
          check (cpuFb.size == gpuFb.size && maxD ≤ 2) s!"CPU vs GPU delta {maxD} ({label})"
      IO.println "lean-ui self-test: image texture: CPU vs GPU readback within 2 levels (17 cases)"
      -- Zero copy: the GPU imports a DMA-BUF (a LINEAR memfd here, which lavapipe accepts) with no
      -- CPU pixels at all, and must draw what the CPU draws from the same bytes. XB24's padding
      -- byte must read as opaque.
      if (← rbRef.get).dev.hasDmabufImport then
        -- The modifier query behind every explicit-modifier import (reported: the spec does not
        -- promise a sampleable LINEAR, and an import without it degrades on its own).
        let mods ← Vk.drmFormatModifiers (← rbRef.get).dev Vk.VK_FORMAT_B8G8R8A8_UNORM
        if (← rbRef.get).dev.hasDrmModifiers then
          IO.println s!"lean-ui self-test: image texture: {mods.size} DRM modifiers for B8G8R8A8, sampleable LINEAR: {mods.any fun (m, planes, feats) => m == 0 && planes == 1 && feats &&& 1 != 0}"
        let solid := mkImage 64 48 7 30
        let mut padded := ByteArray.emptyWithCapacity solid.rgba.size
        for i in [:solid.rgba.size] do
          padded := padded.push (if i % 4 == 3 then 17 else solid.rgba.get! i)
        let half := mkImage 64 48 8 70
        let mut solidPx := solid.rgba
        for i in [:64 * 48] do solidPx := solidPx.set! (i * 4 + 3) 255
        let solidRef : RasterImage := { solid with rgba := solidPx }
        -- AR24 (B,G,R,A bytes) with rows 268 bytes apart: no driver pitch, so the import fails and
        -- the buffer is read and uploaded instead of showing the placeholder.
        let mut oddPitch := ByteArray.emptyWithCapacity (268 * 48)
        for y in [:48] do
          for x in [:64] do
            let i := (y * 64 + x) * 4
            for c in [2, 1, 0, 3] do oddPitch := oddPitch.push (half.rgba.get! (i + c))
          for _ in [:12] do oddPitch := oddPitch.push 0xEE
        -- A tiled buffer lavapipe cannot import, right after an imported one: the placeholder on both
        -- renderers, and the imported texture goes back to FOREIGN.
        let tiledRef : RasterImage := { half with generation := 71 }
        for (label, fourcc, bytes, ref, pitch, modifier) in [("AB24", (0x34324241 : UInt32), half.rgba, half, 64 * 4, (0 : UInt64)),
            ("XB24", (0x34324258 : UInt32), padded, solidRef, 64 * 4, 0),
            -- A modifier of an unassigned vendor (0xf0, bits 56-63): no device lists it, with or
            -- without the modifier extension, so the import is refused before vkCreateImage.
            ("tiled, not importable, after an import", (0x34324241 : UInt32), half.rgba, tiledRef, 64 * 4, 0xf000000000000001),
            ("AB24 again", (0x34324241 : UInt32), half.rgba, half, 64 * 4, 0),
            -- No image at all after an import (`modifier` 1 marks it): the placeholder again.
            ("no image after an import", (0x34324241 : UInt32), half.rgba, tiledRef, 64 * 4, 1),
            ("AR24 at a pitch the driver rejects", (0x34325241 : UInt32), oddPitch, half, 268, 0)] do
          let fd ← FFI.memfdFromBytes bytes
          try
            let dmabuf : DmabufImage := { fourcc := fourcc, modifier := modifier, planes := #[(fd, 0, pitch.toUInt32)] }
            let dm : RasterImage :=
              { width := 64, height := 48, rgba := ByteArray.empty, generation := ref.generation, dmabuf := some dmabuf }
            let sc := scene ref.generation
            let (cpuFb, _) := Vulkan.rasterizeScene vw vh 0 atlas sc (if modifier != 0 then #[] else #[ref])
            let (rb', res) ← Vk.renderOffscreenInstanced (← rbRef.get) vw vh 0 atlas sc
              (images := if modifier == 1 then #[] else #[dm])
            rbRef.set rb'
            -- Zero-copy, not the CPU read of a LINEAR buffer: only lavapipe imports a memfd as a
            -- DMA-BUF; hardware GPUs reject memfd and fall back to the LINEAR CPU read, so assert
            -- positive zero-copy import on CPU devices or when `LEANUI_REQUIRE_DMABUF=1`.
            let assertImport := rb0.dev.deviceType == Vk.VK_PHYSICAL_DEVICE_TYPE_CPU ||
              (← IO.getEnv "LEANUI_REQUIRE_DMABUF") == some "1"
            let wantImported := label == "AB24" || label == "XB24" || label == "AB24 again"
            let mustReject := modifier != 0
            -- Mesa 26.3+ lavapipe accepts 4-byte-aligned linear pitches (268) via zero-copy
            -- DMA-BUF import, whereas older Mesa rejects them and falls back to CPU upload.
            if (assertImport && wantImported) || mustReject then
              check (rb'.pipe.imageImported == wantImported)
                s!"DMA-BUF {label}: imported {rb'.pipe.imageImported}, expected {wantImported}"
            match res with
            | .error e => throw (IO.userError s!"image texture: DMA-BUF render failed ({label}): {e}")
            | .ok gpuFb =>
              -- Imported texels match exactly on lavapipe (≤ 1 LSB on hardware GPUs); the
              -- placeholder's SDF edges within the usual 2.
              let mut maxD := 0
              for i in [:min cpuFb.size gpuFb.size] do
                let x := (cpuFb.get! i).toNat
                let y := (gpuFb.get! i).toNat
                maxD := max maxD (if x ≥ y then x - y else y - x)
              let tol := if modifier != 0 then 2 else if rb0.dev.deviceType == Vk.VK_PHYSICAL_DEVICE_TYPE_CPU then 0 else 1
              check (cpuFb.size == gpuFb.size && maxD ≤ tol)
                s!"DMA-BUF {label} differs from the CPU frame (delta {maxD})"
          finally
            FFI.fdClose fd
        IO.println "lean-ui self-test: image texture: DMA-BUF imports match the CPU frame (6 cases)"
      else if (← IO.getEnv "LEANUI_REQUIRE_DMABUF") == some "1" then
        throw (IO.userError "image texture: DMA-BUF import unavailable on this Vulkan device")
      else
        IO.println "lean-ui self-test: image texture: DMA-BUF import unavailable on this Vulkan device, skipped"
    finally
      Vk.destroyOffscreenReadback (← rbRef.get)
  else if (← IO.getEnv "LEANUI_REQUIRE_GPU") == some "1" then
    throw (IO.userError "image texture: no Vulkan device for the GPU readback")
  else
    IO.println "lean-ui self-test: image texture: no Vulkan device, GPU readback skipped"

end LeanUI.SelfTest

def main : IO UInt32 := do
  try
    -- Plane fds of one DMA-BUF are the same file; another buffer is not.
    let a ← LeanUI.FFI.memfdFromBytes (ByteArray.mk #[1, 2, 3, 4])
    let b ← LeanUI.FFI.memfdFromBytes (ByteArray.mk #[1, 2, 3, 4])
    let a2 ← LeanUI.FFI.fdDup a
    let same ← LeanUI.FFI.fdSameFile a a2
    let other ← LeanUI.FFI.fdSameFile a b
    for fd in [a, b, a2] do LeanUI.FFI.fdClose fd
    unless same && !other do throw (IO.userError s!"fdSameFile: dup {same}, other buffer {other}")
    LeanUI.SelfTest.mixedScrollSelfTest
    LeanUI.SelfTest.hoverDamageSelfTest
    LeanUI.SelfTest.runtimeLifecycleSelfTest
    LeanUI.SelfTest.wordMotionAndSelectionSelfTest
    LeanUI.SelfTest.indexedLruSelfTest
    LeanUI.jsonSelfTest
    LeanUI.WebView.selfTest
    LeanUI.SelfTest.imageTextureSelfTest
    IO.println "lean-ui self-test: ok"
    return 0
  catch e =>
    IO.eprintln s!"lean-ui self-test: {e}"
    return 1
