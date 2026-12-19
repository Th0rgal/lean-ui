import LeanUI.FrameStats
import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Kit.Theme
import LeanUI.Kit.Icons
import LeanUI.Kit.Selection
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.Toolbar
import LeanUI.Kit.ContextMenu
import LeanUI.Kit.CommandPalette
/-!
# LeanUI.Kit.AppShell — Resizable `220px` Frosted Shell, Touchpad `1.65x` / Wheel `3.5x` Physics & Overlays

Provides the opinionated application shell shared across Orb, Scribe, Folio Photos, Fuji Bridge,
and Murmure:
- **Resizable `220px` sidebar** (`160..420px`, `±4px` divider grab band with `ew-resize` cursor `26`,
  double-click divider within `400ms` resets immediately to `220px`).
- **Sub-pixel touchpad `1.65x` / wheel `3.5x` kinetic scroll physics** (`ScrollPhysics`) matching
  Orb's Dec 2026 Cursor-grade inertial scrolling with immediate hold/axis_stop braking.
- **Unified scene composition** (`composeAppShellScene`):
  1. Frosted left sidebar (`#121313` @ `78%` `0xC7` Dark / `#F6F6F4` @ `86%` `0xDB` Light) + `1px`
     `pal.borderSubtle` vertical divider.
  2. Opaque `100%` main stage (`#141414` / `#FFFFFF` Operational, `#131110` / `#FBFAF6` Editorial,
     or `#0B0B0C` Darkroom) — supporting declarative `WidgetNode` stage trees, custom raw `Prim`
     layers (such as `VirtualMasonryGrid` or `Prim.image` WPE WebView zero-copy DMA-BUF slot `0`),
     or both!
  3. Floating adaptive Dark/Light `ContextMenu` panels (up to 3 cascading levels).
  4. Full-window `560px` `CommandPalette` modal overlay (`Cmd+K` / `Cmd+Shift+F`).
-/
namespace LeanUI.Kit.AppShell

open LeanUI
open LeanUI.Kit
open LeanUI.Kit.Theme
open LeanUI.Kit.SidebarTree
open LeanUI.Kit.ContextMenu
open LeanUI.Kit.CommandPalette

def sidebarDefaultWidthPx : Nat := 220
def sidebarMinWidthPx : Nat := 160
def sidebarMaxWidthPx : Nat := 420
def dividerGrabHalfWidthPx : Nat := 4
def dividerDoubleClickWindowMs : Nat := 400

/-- Clamp a logical sidebar width into `[160..420]`. -/
@[inline] def clampSidebarWidth (w : Nat) : Nat :=
  max sidebarMinWidthPx (min sidebarMaxWidthPx w)

/-- Mutable shell geometry & divider-drag state. -/
structure ShellLayoutState where
  sidebarVisible : Bool := true
  sidebarWidthPx : Nat := sidebarDefaultWidthPx
  resizingDivider : Bool := false
  lastDividerClickMs : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace ShellLayoutState

/-- Effective logical sidebar width (`0` when hidden). -/
@[inline] def effectiveSidebarWidthPx (st : ShellLayoutState) : Nat :=
  if st.sidebarVisible then clampSidebarWidth st.sidebarWidthPx else 0

/-- Effective device-pixel sidebar width at `scale120`. -/
@[inline] def effectiveSidebarWidthDev (st : ShellLayoutState) (scale120 : Nat) : Nat :=
  let scale := if scale120 == 0 then 120 else scale120
  (roundDev scale (pxToSub st.effectiveSidebarWidthPx)).toNat

/-- Whether logical X coordinate `lx` lies within `±4px` of the visible sidebar divider. -/
@[inline] def nearDivider (st : ShellLayoutState) (lx : Int) : Bool :=
  if !st.sidebarVisible then false
  else (lx - (st.effectiveSidebarWidthPx : Int)).natAbs ≤ dividerGrabHalfWidthPx

/-- Toggle sidebar visibility (`Cmd+B` / topbar sidebar button). -/
@[inline] def toggleSidebar (st : ShellLayoutState) : ShellLayoutState :=
  { st with sidebarVisible := !st.sidebarVisible, resizingDivider := false }

/-- Handle primary button press/release on the divider (including double-click reset to `220px`).
Returns `(nextState, consumed)`. -/
def onDividerButton (st : ShellLayoutState) (lx : Int) (down : Bool) (nowMs : Nat) :
    ShellLayoutState × Bool :=
  if !down then
    if st.resizingDivider then ({ st with resizingDivider := false }, true)
    else (st, false)
  else if st.nearDivider lx then
    if st.lastDividerClickMs > 0 && nowMs - st.lastDividerClickMs ≤ dividerDoubleClickWindowMs then
      ({ st with
          sidebarWidthPx := sidebarDefaultWidthPx
          resizingDivider := false
          lastDividerClickMs := 0 }, true)
    else
      ({ st with
          resizingDivider := true
          lastDividerClickMs := nowMs }, true)
  else
    (st, false)

/-- Update `sidebarWidthPx` while dragging the divider at logical `lx`. -/
def onDividerDrag (st : ShellLayoutState) (lx : Int) : ShellLayoutState × Bool :=
  if !st.resizingDivider then (st, false)
  else
    let nextW := clampSidebarWidth (max 0 lx).toNat
    ({ st with sidebarWidthPx := nextW }, nextW != st.sidebarWidthPx)

/-- Wayland `wp_cursor_shape_device_v1` cursor override (`26` = `ew-resize`) when hovering/dragging divider. -/
@[inline] def cursorOverride (st : ShellLayoutState) (lx : Int) : Option UInt32 :=
  if st.resizingDivider || st.nearDivider lx then some 26 else none

end ShellLayoutState

/-! ## Sub-Pixel Touchpad `1.65x` / Wheel `3.5x` Kinetic Scroll Physics -/

/-- Sub-pixel scroll accumulator and kinetic coasting state (`1.65x` touchpad, `3.5x` mouse wheel). -/
structure ScrollPhysics where
  offsetPx : Nat := 0
  limitPx : Nat := 0
  remSub : Int := 0
  velPxPerMs : Float := 0.0
  lastEventMs : Nat := 0
  coasting : Bool := false
  isTouchpad : Bool := true
  deriving Repr, Inhabited

namespace ScrollPhysics

/-- Touchpad scale (`1.65x = 165/100`) vs discrete mouse wheel scale (`3.5x = 350/100`). -/
def applyScrollDelta (sp : ScrollPhysics) (dySub : Int) (nowMs : Nat) (isTouchpad : Bool := true) :
    ScrollPhysics :=
  let multNum : Int := if isTouchpad then 165 else 350
  let scaledSub : Int := (dySub * multNum) / 100
  let totalSub : Int := sp.remSub + scaledSub
  let wholePx : Int := totalSub.tdiv 64
  let nextRem : Int := totalSub - wholePx * 64
  let rawNext : Int := (sp.offsetPx : Int) + wholePx
  let clamped : Nat := (max 0 (min rawNext (sp.limitPx : Int))).toNat
  let dtMs : Nat := if sp.lastEventMs > 0 && nowMs > sp.lastEventMs then min 64 (nowMs - sp.lastEventMs) else 16
  let instVel : Float := Float.ofInt scaledSub / (64.0 * Float.ofNat (max 2 dtMs))
  let isLiftDip : Bool :=
    isTouchpad && Float.abs sp.velPxPerMs ≥ 0.06 &&
    Float.abs instVel < Float.abs sp.velPxPerMs * 0.35 &&
    sp.velPxPerMs * instVel ≥ 0.0 && dtMs ≤ 45
  let blendedVel : Float :=
    if !isTouchpad then 0.0
    else if isLiftDip then sp.velPxPerMs * 0.85
    else if sp.lastEventMs > 0 && nowMs - sp.lastEventMs ≤ 120 then
      sp.velPxPerMs * 0.45 + instVel * 0.55
    else instVel
  { sp with
    offsetPx := clamped
    remSub := nextRem
    velPxPerMs := blendedVel
    lastEventMs := nowMs
    coasting := false
    isTouchpad := isTouchpad }

/-- Handle `Event.scrollStop`: launch kinetic coasting on touchpad lift, or brake immediately on hold. -/
def onScrollStop (sp : ScrollPhysics) (launchInertia : Bool) (nowMs : Nat) : ScrollPhysics :=
  let gapMs := if sp.lastEventMs > 0 && nowMs > sp.lastEventMs then nowMs - sp.lastEventMs else 0
  let vel :=
    if gapMs > 115 then 0.0
    else if gapMs > 35 then sp.velPxPerMs * Float.exp (-(Float.ofNat (gapMs - 35)) / 80.0)
    else sp.velPxPerMs
  if launchInertia && Float.abs vel ≥ 0.025 then
    { sp with coasting := true, velPxPerMs := vel, lastEventMs := nowMs }
  else
    { sp with coasting := false, velPxPerMs := 0.0, remSub := 0 }

/-- Advance kinetic coasting at `nowMs` (`~125 Hz` exponential friction `tau = 380 ms`). -/
def stepCoast (sp : ScrollPhysics) (nowMs : Nat) : ScrollPhysics × Bool :=
  if !sp.coasting then (sp, false)
  else
    let dt := if sp.lastEventMs > 0 && nowMs > sp.lastEventMs then min 50 (nowMs - sp.lastEventMs) else 8
    let decay := Float.exp (-(Float.ofNat dt) / 380.0)
    let nextVel := sp.velPxPerMs * decay
    let stepSub : Int := (sp.velPxPerMs * Float.ofNat dt * 64.0).toInt64.toInt
    let acc := sp.remSub + stepSub
    let wholePx := acc.tdiv 64
    let rawNext : Int := (sp.offsetPx : Int) + wholePx
    let clamped : Nat := (max 0 (min rawNext (sp.limitPx : Int))).toNat
    if Float.abs nextVel < 0.012 || (wholePx != 0 && clamped == sp.offsetPx) then
      ({ sp with offsetPx := clamped, coasting := false, velPxPerMs := 0.0, remSub := 0, lastEventMs := nowMs },
       clamped != sp.offsetPx)
    else
      ({ sp with
          offsetPx := clamped
          velPxPerMs := nextVel
          remSub := acc - wholePx * 64
          lastEventMs := nowMs },
       clamped != sp.offsetPx)

end ScrollPhysics

/-- Shaper callback signature (`(atlas, scale120, node) -> IO (atlas, shapedNode)`), polymorphic over
`α` so `LeanUI.Kit.AppShell` stays 100% pure (`0` FFI) while specializing to `Text.GlyphAtlasCache`
at runtime via `LeanUI.Kit.Shaper.toTreeShaper`. -/
abbrev TreeShaper (α : Type) := α → Nat → WidgetNode → IO (α × WidgetNode)

/-- Shape, lay out, and lower a `WidgetNode` placed at logical `(originX, originY)` of size `(wPx, hPx)`. -/
def renderPlacedWidget {α : Type} (shape : TreeShaper α) (atlas : α) (scale120 : Nat)
    (theme : LeanUI.Theme) (focus : FocusState) (originXPx originYPx : Int) (wPx hPx : Nat)
    (node : WidgetNode) (probe : FrameStats.Probe := none) : IO (α × SceneOutput) := do
  let t0 ← FrameStats.start probe
  let (ac, shaped) ← shape atlas scale120 node
  let t1 ← FrameStats.start probe
  let oxSub : SubPx := pxToSub (max 0 originXPx).toNat
  let oySub : SubPx := pxToSub (max 0 originYPx).toNat
  let box := layoutNode scale120 focus.owner theme.palette.focusRing
    oxSub oySub (pxToSub (max 1 wPx)) (pxToSub (max 1 hPx)) shaped.toLayoutNode
  let t2 ← FrameStats.start probe
  let out := buildSceneFromLayout scale120 focus theme shaped box (recordNodes := false)
  if let some ref := probe then FrameStats.addWidget ref t0 t1 t2 (← IO.monoNanosNow)
  return (ac, out)

/-- Full declarative specification passed to `composeAppShellScene`. -/
structure AppShellFrameSpec where
  theme : LeanUI.Theme
  layout : ShellLayoutState := {}
  topbar : SidebarTopbarConfig := {}
  sidebarRows : Array SidebarRow := #[]
  sidebarSelection : SelectionState String := {}
  sidebarScrollYPx : Nat := 0
  inlineRename : Option InlineRenameState := none
  hoveredHitId : Option Nat := none
  spinnerPhase : Nat := 0
  stageWidget : Option WidgetNode := none
  stageCustomPrims : Array Prim := #[]
  stageCustomHitsSub : List (EntityId × Rect) := []
  contextMenu : Option ContextMenuState := none
  palette : PaletteState := {}
  paletteItems : Array PaletteItem := #[]
  focus : FocusState := {}

/-- Compose a complete `(atlas, clearColor, scene, hitRegionsSub, focusableOrder)` tuple (definitionally
equal to `Runtime.FrameView` when `α = Text.GlyphAtlasCache`) for an `AppShellFrameSpec` at device buffer
`(devW, devH)` and fractional scale `scale120`:
- Clears `0x00000000` so the frosted sidebar (`0xC7` Dark / `0xDB` Light) composites over Wayland
  compositor blur, while painting the `100%` opaque main-stage background behind `stageWidget` /
  `stageCustomPrims`! -/
def composeAppShellScene {α : Type} (shape : TreeShaper α) (atlas0 : α)
    (devW devH scale120 : Nat) (spec : AppShellFrameSpec) (probe : FrameStats.Probe := none) :
    IO (α × Color × Scene × List (EntityId × Rect) × List EntityId) := do
  let sc := max 1 scale120
  let logW : Nat := max 1 ((devW * 120) / sc)
  let logH : Nat := max 1 ((devH * 120) / sc)
  let sbLogW : Nat := spec.layout.effectiveSidebarWidthPx
  let sbDevW : Nat := spec.layout.effectiveSidebarWidthDev sc
  let stageLogW : Nat := max 1 (logW - min logW sbLogW)
  let stageDevW : Nat := devW - min devW sbDevW
  let pal := spec.theme.palette

  let mut atlas := atlas0
  -- 1. Main stage opaque canvas backdrop (`100%` opaque `#141414`/`#FFFFFF` or `#131110`/`#FBFAF6` or `#0B0B0C`)
  let mut scene : Scene :=
    if stageDevW > 0 then
      #[.quad ⟨(sbDevW : Int), 0, (stageDevW : Int), (devH : Int)⟩ (withAlpha pal.canvas 0xFF) 0 0 0]
    else #[]
  let mut hits : List (EntityId × Rect) := []
  let mut focusOrder : List EntityId := []

  -- 2. Frosted left sidebar + `1px` `borderSubtle` divider
  if spec.layout.sidebarVisible && sbLogW > 0 then
    let sbNode := buildKitSidebar spec.theme sbLogW logH spec.topbar spec.sidebarRows
      spec.sidebarSelection spec.sidebarScrollYPx spec.hoveredHitId spec.inlineRename spec.spinnerPhase
    let (ac1, sbOut) ← renderPlacedWidget shape atlas sc spec.theme spec.focus 0 0 sbLogW logH sbNode probe
    atlas := ac1
    let divW : Int := max 1 ((sc : Int) / 120)
    let divPrim : Prim := .quad ⟨max 0 ((sbDevW : Int) - divW), 0, divW, (devH : Int)⟩ pal.borderSubtle 0 0 0
    scene := scene ++ #[.clipPush ⟨0, 0, (sbDevW : Int), (devH : Int)⟩] ++ sbOut.prims ++ #[divPrim, .clipPop]
    hits := hits ++ sbOut.hitRegionsSub
    focusOrder := focusOrder ++ sbOut.focusableOrder

  -- 3. Declarative stage widget tree (header toolbar, cards, inspectors, settings)
  if let some stg := spec.stageWidget then
    if stageDevW > 0 then
      let (ac2, stgOut) ← renderPlacedWidget shape atlas sc spec.theme spec.focus
        (sbLogW : Int) 0 stageLogW logH stg probe
      atlas := ac2
      scene := scene ++ #[.clipPush ⟨(sbDevW : Int), 0, (stageDevW : Int), (devH : Int)⟩] ++
        stgOut.prims ++ #[.clipPop]
      hits := hits ++ stgOut.hitRegionsSub
      focusOrder := focusOrder ++ stgOut.focusableOrder

  -- 4. Custom high-throughput stage primitives (`VirtualMasonryGrid`, `Prim.image` WPE DMA-BUF, Lightbox)
  if !spec.stageCustomPrims.isEmpty then
    scene := scene ++ spec.stageCustomPrims
  if !spec.stageCustomHitsSub.isEmpty then
    hits := hits ++ spec.stageCustomHitsSub

  -- 5. Floating adaptive Dark/Light `ContextMenu` panels (up to 3 cascading levels, painter's Z-order on top)
  if let some cm := spec.contextMenu then
    let panels := buildContextMenuPanels spec.theme cm (logW : Int) (logH : Int)
    let mut menuHits : List (EntityId × Rect) := []
    for (r, pNode) in panels do
      let (acM, mOut) ← renderPlacedWidget shape atlas sc spec.theme spec.focus
        r.x r.y r.w.toNat r.h.toNat pNode probe
      atlas := acM
      scene := scene ++ mOut.prims
      menuHits := menuHits ++ mOut.hitRegionsSub
    -- Mask background stage/sidebar hit regions while context menu is open (Bug L8 / ScrollReachabilitySpec)
    hits := menuHits

  -- 6. Full-window `560px` `CommandPalette` modal overlay (`Cmd+K` / `Cmd+Shift+F`)
  if spec.palette.isOpen then
    let palNode := buildCommandPaletteWidget spec.theme logW logH spec.palette spec.paletteItems
    let (acP, pOut) ← renderPlacedWidget shape atlas sc spec.theme spec.focus 0 0 logW logH palNode probe
    atlas := acP
    scene := scene ++ pOut.prims
    -- While modal palette is open, palette hit regions take exclusive top priority
    hits := pOut.hitRegionsSub
    focusOrder := pOut.focusableOrder

  return (atlas, 0x00000000, scene, hits, focusOrder)

end LeanUI.Kit.AppShell
