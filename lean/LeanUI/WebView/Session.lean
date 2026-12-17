import LeanUI.Kernel
import LeanUI.Style
/-!
# LeanUI.WebView.Session — Shared Verified Hybrid `AppShell` + `WebView` Input, Grab & Scroll Router

Consolidates the ~600 LOC of duplicated pointer, fractional-scale stage split, implicit grab, and
subpixel touchpad scroll routing previously copy-pasted across `OrbDesktop/WpeShell.lean` and
`ScribeDesktop/Main.lean`:
- **Exact fractional-scale stage partition (`StagePartitionSpec`)**: `splitDevX` partitions
  `[0, devW)` into `[0, B)` (native sidebar) and `[B, devW)` (WebView stage) with `0` overlap and
  `0` gap at `1.6x` (`scale120 = 192`) and any resizable `sidebarWidth ∈ [160, 420]`.
- **Unbiased subpixel pointer rounding (`roundSubToDev`)**: converts Wayland `1/64`-px `SubPx`
  coordinates to device pixels via round-to-nearest instead of floor truncation.
- **Implicit pointer grab across panes**: drags started inside `webStage`, `divider`, or `sidebar`
  stay locked to the origin pane until button release or window focus loss.
- **Lossless subpixel scroll flags (`ORB_WV_SCROLL_SUBPX | ORB_WV_SCROLL_FINGER | ORB_WV_SCROLL_STOP`)**:
  forwards raw `1/64`-px `SubPx` deltas without integer truncation (`Bug L2` cure).
-/
namespace LeanUI.WebView

/-- `ORB_WV_IN_SCROLL` protocol flags matching `webview-host/host.h`. -/
def scrollFlagSubpx  : UInt32 := 1
def scrollFlagFinger : UInt32 := 2
def scrollFlagStop   : UInt32 := 4

/-- Target pane owning an active pointer interaction in a hybrid window. -/
inductive HybridGrabTarget where
  | sidebar
  | divider
  | webStage
  deriving DecidableEq, Repr, Inhabited

/-- Pure session state for routing Wayland pointer/scroll/focus events between native `AppShell`
    chrome and out-of-process `LeanUI.WebView`. -/
structure HybridInputSession where
  grab : Option HybridGrabTarget := none
  held : List UInt32 := []
  lastSubX : Int := 0
  lastSubY : Int := 0
  webFocused : Bool := false
  activeScale120 : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace HybridInputSession

/-- Clamped device-pixel split `B ∈ [0, devW]` between native sidebar and WebView stage. -/
@[inline] def splitDevX (devW scale120 : Nat) (sidebarVisible : Bool) (sidebarLogicalW : Nat) : Nat :=
  let sc := if scale120 == 0 then 120 else scale120
  let raw := if sidebarVisible then (roundDev sc (pxToSub sidebarLogicalW)).toNat else 0
  min devW raw

/-- WebView stage device dimensions `(stageDevW, stageDevH)` (each clamped to `≥ 1` for WPE). -/
@[inline] def webStageSizeDev (devW devH scale120 : Nat)
    (sidebarVisible : Bool) (sidebarLogicalW : Nat) : Nat × Nat :=
  let b := splitDevX devW scale120 sidebarVisible sidebarLogicalW
  (max 1 (devW - b), max 1 devH)

/-- Unbiased round-to-nearest conversion from logical `SubPx` (`1/64` px) to device pixels. -/
@[inline] def roundSubToDev (scale120 : Nat) (subCoord : Int) : Int :=
  roundDev (if scale120 == 0 then 120 else scale120) subCoord

/-- Convert logical `SubPx` `(subX, subY)` into signed WebView stage-local device pixels `(wx, wy)`. -/
@[inline] def toWebStagePointDev (devW scale120 : Nat) (sidebarVisible : Bool)
    (sidebarLogicalW : Nat) (subX subY : Int) : Int32 × Int32 :=
  let b : Int := splitDevX devW scale120 sidebarVisible sidebarLogicalW
  let dx := roundSubToDev scale120 subX - b
  let dy := roundSubToDev scale120 subY
  (Int32.ofInt dx, Int32.ofInt dy)

/-- Classify which pane owns an ungrabbed pointer event at `subX` given `dividerGrabPx` (default `4 px`). -/
@[inline] def classifyTarget (devW scale120 : Nat) (sidebarVisible : Bool)
    (sidebarLogicalW : Nat) (subX : Int) (dividerGrabPx : Nat := 4) : HybridGrabTarget :=
  if !sidebarVisible then .webStage
  else
    let b : Int := splitDevX devW scale120 true sidebarLogicalW
    let sc := if scale120 == 0 then 120 else scale120
    let divHalfDev : Nat := max 2 ((dividerGrabPx * sc + 60) / 120)
    let dx := roundSubToDev sc subX
    if Int.natAbs (dx - b) ≤ divHalfDev then .divider
    else if dx < b then .sidebar
    else .webStage

/-- Update session on pointer button event, preserving implicit grab until button release. -/
def onPointerButton (s : HybridInputSession) (devW scale120 : Nat) (sidebarVisible : Bool)
    (sidebarLogicalW : Nat) (subX subY : Int) (down : Bool) (button : UInt32 := 0x110) :
    HybridInputSession × HybridGrabTarget :=
  let s0 := { s with lastSubX := subX, lastSubY := subY }
  let hit := classifyTarget devW scale120 sidebarVisible sidebarLogicalW subX
  let target := if hit == .divider && button != 0x110 then
      if roundSubToDev scale120 subX < Int.ofNat (splitDevX devW scale120 sidebarVisible sidebarLogicalW)
      then HybridGrabTarget.sidebar else .webStage
    else hit
  let owner := s.grab.getD target
  if down then
    let held := if s.held.contains button then s.held else button :: s.held
    ({ s0 with grab := some owner, held, webFocused := owner == .webStage }, owner)
  else
    let held := s.held.erase button
    let next := if held.isEmpty then none
      else if owner == .divider && button == 0x110 then
        some (if roundSubToDev scale120 subX < Int.ofNat (splitDevX devW scale120 sidebarVisible sidebarLogicalW)
              then HybridGrabTarget.sidebar else .webStage)
      else s.grab
    ({ s0 with held, grab := next }, owner)

/-- Update session on pointer move, keeping implicit grab locked across pane boundaries. -/
def onPointerMove (s : HybridInputSession) (devW scale120 : Nat) (sidebarVisible : Bool)
    (sidebarLogicalW : Nat) (subX subY : Int) :
    HybridInputSession × HybridGrabTarget :=
  let s0 := { s with lastSubX := subX, lastSubY := subY }
  let owner := s0.grab.getD (classifyTarget devW scale120 sidebarVisible sidebarLogicalW subX)
  (s0, owner)

/-- Clear active pointer grab on window focus loss or modal takeover. -/
@[inline] def clearGrab (s : HybridInputSession) : HybridInputSession :=
  { s with grab := none, held := [] }

/-- Handle a Wayland fractional DPI change (`wp_fractional_scale_v1.preferred_scale`, e.g. moving a
hybrid window between `eDP-1 @ 1.6x` (`192`) and external `DP-1 @ 1.0x` (`120`) / `2.0x` (`240`)
mid-drag, `W11-1`): normalizes `0 -> 120`, adopts the initial scale without dropping an active grab
when `s.activeScale120 == 0`, preserves `grab` when `scale120` is unchanged, and releases any active
pointer grab and held buttons when `scale120` changes (returning `hadWebGrab = true` exclusively when
`.webStage` owned the grab so callers never emit spurious WebView releases for sidebar/divider drags). -/
def onScaleChange (s : HybridInputSession) (newScale120 : Nat) : HybridInputSession × Bool :=
  let sc := if newScale120 == 0 then 120 else newScale120
  if s.activeScale120 == 0 then
    ({ s with activeScale120 := sc }, false)
  else if sc == s.activeScale120 then
    (s, false)
  else
    ({ s with grab := none, held := [], activeScale120 := sc }, s.grab == some .webStage)

/-- Primary-button drag still owned by the WebView stage (`0x110` held). -/
@[inline] def webPrimaryDragActive (s : HybridInputSession) : Bool :=
  s.grab == some .webStage && s.held.contains 0x110

/-- Buttons to release when the pointer leaves the window: only a web-stage grab. -/
@[inline] def buttonsToReleaseOnLeave (s : HybridInputSession) : List UInt32 :=
  if s.grab == some .webStage then s.held else []

/-- Stage-local hover or in-drag replay point. `none` outside the window or while a modal is open;
otherwise the last pointer mapped into the WebView stage when a primary web drag is active, or when
idle and the point is still inside the stage (`wx ≥ 0`). -/
def hoverReplayPointDev? (s : HybridInputSession) (devW scale120 : Nat) (sidebarVisible : Bool)
    (sidebarLogicalW : Nat) (pointerInside : Bool) (modalOpen : Bool := false) : Option (Int32 × Int32) :=
  if !pointerInside || modalOpen then
    none
  else
    let pt := toWebStagePointDev devW scale120 sidebarVisible sidebarLogicalW s.lastSubX s.lastSubY
    let onWeb := classifyTarget devW scale120 sidebarVisible sidebarLogicalW s.lastSubX == .webStage
    if s.webPrimaryDragActive || (s.grab.isNone && onWeb) then some pt else none

/-- Encode a Wayland `.scroll` (`dxSub`, `dySub` in `1/64` logical px) into a lossless
    `WebView.InputEvent.scroll` packet (`ORB_WV_SCROLL_SUBPX`, plus `ORB_WV_SCROLL_FINGER` when touchpad). -/
@[inline] def encodeScrollSubPx (dxSub dySub : Int) (wpeMods : UInt32)
    (isFinger : Bool := true) : Option ( Int32 × Int32 × UInt32 × UInt32 ) :=
  if dxSub == 0 && dySub == 0 then none
  else
    let flags := scrollFlagSubpx ||| (if isFinger then scrollFlagFinger else 0)
    some (Int32.ofInt dxSub, Int32.ofInt dySub, wpeMods, flags)

/-- Encode a Wayland `.scrollStop` (`wl_pointer.axis_stop`) into a WebView kinetic-coast packet. -/
@[inline] def encodeScrollStop (wpeMods : UInt32) (isFinger : Bool) :
    Int32 × Int32 × UInt32 × UInt32 :=
  let flags := scrollFlagSubpx ||| scrollFlagStop ||| (if isFinger then scrollFlagFinger else 0)
  (0, 0, wpeMods, flags)

end HybridInputSession

/-- Active document source tracked for zero-data-loss `orb-webview-host` crash recovery (`W11-1`). -/
inductive WebViewLoadSource where
  | none
  | url (uri : String)
  | html (markup : String)
  deriving DecidableEq, Repr, Inhabited

/-- Bounded non-zero `UInt32` surface dimension (`[1, 65535]`) preventing `UInt32.ofNat` wrap-to-zero (`W11-1`). -/
@[inline] def clampWebViewDimU32 (dim : Nat) : UInt32 :=
  UInt32.ofNat (min 65535 (max 1 dim))

/-- Bounded non-zero `UInt32` fractional `scale120` (`[1, 1200]`, mapping `0 -> 120`, `W11-1`). -/
@[inline] def clampWebViewScale120U32 (scale120 : Nat) : UInt32 :=
  let sc := if scale120 == 0 then 120 else scale120
  UInt32.ofNat (min 1200 sc)

/-- Concrete respawn instructions emitted when an out-of-process WPE host disconnects (`W11-1`). -/
structure WebViewRecoveryPlan where
  widthDev : UInt32
  heightDev : UInt32
  scale120 : UInt32
  zeroCopy : Bool
  source : WebViewLoadSource
  scrollXSub : Int
  scrollYSub : Int
  draftPayload : Option String
  deriving DecidableEq, Repr, Inhabited

/-- Pure state tracker for out-of-process `orb-webview-host` crash isolation & bounded zero-data-loss
auto-respawn (`LEAN_UI_STABILITY_PLAN.md` §5.2 Axis A, `W11-1`): records the active URL/HTML, device
dimensions, `scale120`, DMA-BUF `zeroCopy` mode, `1/64`-px scroll offset, and unsaved draft payload,
while bounding consecutive respawns by `maxRespawns` and suppressing duplicate disconnect polls while
`hostAlive = false`. -/
structure WebViewRecoveryState where
  widthDev : Nat := 1
  heightDev : Nat := 1
  scale120 : Nat := 120
  zeroCopy : Bool := false
  source : WebViewLoadSource := .none
  scrollXSub : Int := 0
  scrollYSub : Int := 0
  draftPayload : Option String := Option.none
  respawnCount : Nat := 0
  maxRespawns : Nat := 5
  hostAlive : Bool := true
  respawnPending : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace WebViewRecoveryState

@[inline] def recordResize (st : WebViewRecoveryState) (w h sc120 : Nat) : WebViewRecoveryState :=
  { st with
    widthDev := max 1 w
    heightDev := max 1 h
    scale120 := if sc120 == 0 then 120 else sc120 }

@[inline] def recordLoadURL (st : WebViewRecoveryState) (uri : String)
    (resetScroll : Bool := true) (clearDraft : Bool := resetScroll) : WebViewRecoveryState :=
  { st with
    source := .url uri
    scrollXSub := if resetScroll then 0 else st.scrollXSub
    scrollYSub := if resetScroll then 0 else st.scrollYSub
    draftPayload := if clearDraft then Option.none else st.draftPayload
    respawnCount := if resetScroll then 0 else st.respawnCount }

@[inline] def recordLoadHTML (st : WebViewRecoveryState) (markup : String)
    (resetScroll : Bool := true) (clearDraft : Bool := resetScroll) : WebViewRecoveryState :=
  { st with
    source := .html markup
    scrollXSub := if resetScroll then 0 else st.scrollXSub
    scrollYSub := if resetScroll then 0 else st.scrollYSub
    draftPayload := if clearDraft then Option.none else st.draftPayload
    respawnCount := if resetScroll then 0 else st.respawnCount }

@[inline] def recordScrollSubPx (st : WebViewRecoveryState) (sx sy : Int) : WebViewRecoveryState :=
  { st with scrollXSub := sx, scrollYSub := sy }

@[inline] def recordDraft (st : WebViewRecoveryState) (draft : Option String) : WebViewRecoveryState :=
  { st with draftPayload := draft }

@[inline] def recordZeroCopy (st : WebViewRecoveryState) (on : Bool) : WebViewRecoveryState :=
  { st with zeroCopy := on }

/-- Snapshot the current state into a bounded non-zero `WebViewRecoveryPlan` (`W11-1`). -/
@[inline] def toPlan (st : WebViewRecoveryState) : WebViewRecoveryPlan :=
  { widthDev := clampWebViewDimU32 st.widthDev
    heightDev := clampWebViewDimU32 st.heightDev
    scale120 := clampWebViewScale120U32 st.scale120
    zeroCopy := st.zeroCopy
    source := st.source
    scrollXSub := st.scrollXSub
    scrollYSub := st.scrollYSub
    draftPayload := st.draftPayload }

/-- Handle an observed `orb-webview-host` socket EOF / crash (`WebView.fd == none`, `W11-1`):
1. Always clears any active pointer `grab`, held buttons, and `webFocused` on `inp`;
2. Suppresses duplicate respawn emission when `hostAlive == false` (already awaiting respawn) or
   `respawnCount ≥ maxRespawns` (preventing runaway fork loops);
3. Otherwise increments `respawnCount`, transitions `hostAlive := false`, and emits the lossless
   `WebViewRecoveryPlan` preserving active URL/HTML, scroll offset, and unsaved draft. -/
def onHostDisconnect (st : WebViewRecoveryState) (inp : HybridInputSession) :
    WebViewRecoveryState × HybridInputSession × Option WebViewRecoveryPlan :=
  let inpClean : HybridInputSession := { inp with grab := none, held := [], webFocused := false }
  if (!st.hostAlive && st.respawnPending) || st.respawnCount ≥ st.maxRespawns then
    ({ st with hostAlive := false }, inpClean, Option.none)
  else
    let nextSt : WebViewRecoveryState :=
      { st with
        respawnCount := st.respawnCount + 1
        hostAlive := false
        respawnPending := true }
    (nextSt, inpClean, some st.toPlan)

/-- Record completion of a respawn attempt (`ok = true` marks the new host live; `ok = false` clears
`respawnPending` while keeping `hostAlive = false` so a transient spawn failure can retry within
`maxRespawns`, `W11-1` / `Opus M2` cure). -/
@[inline] def markRespawned (st : WebViewRecoveryState) (ok : Bool) : WebViewRecoveryState :=
  { st with hostAlive := ok, respawnPending := false }

/-- Mark the host live on frame acquisition without wiping `respawnCount` (so a page that renders 1
frame and crashes cannot loop past `maxRespawns`, `W11-1` / `Opus M1` cure). -/
@[inline] def onHealthyFrame (st : WebViewRecoveryState) : WebViewRecoveryState :=
  { st with hostAlive := true, respawnPending := false }

/-- Explicitly reset the crash budget after sustained stability or user navigation (`W11-1`). -/
@[inline] def resetRespawnBudget (st : WebViewRecoveryState) : WebViewRecoveryState :=
  { st with respawnCount := 0 }

end WebViewRecoveryState

/-- Unobscured vertical selection bounds `(top, bottom)` matching `computeVisibleSelectionBounds`. -/
def visibleSelectionRange (scrollerTop scrollerBottom : Int) (dockTop? : Option Int) : Int × Int :=
  let bottom :=
    match dockTop? with
    | some dt => if dt > scrollerTop + 16 then min scrollerBottom dt else scrollerBottom
    | none => scrollerBottom
  (scrollerTop, bottom)

/-- Signed per-frame autoscroll delta matching `computeAutoscrollDelta` (clamping `effZone` to half
the viewport height so top/bottom zones never invert on short viewports and respecting `maxStep < 2`). -/
def autoscrollDelta (pointerY top bottom zone maxStep : Int) : Int :=
  let effZone := min zone ((bottom - top) / 2)
  if bottom ≤ top + 16 || effZone ≤ 0 || maxStep ≤ 0 then 0
  else if pointerY < top + effZone then
    let depth := min (effZone * 3) ((top + effZone) - pointerY)
    0 - min maxStep (max 2 ((depth * 10 + effZone / 2) / effZone))
  else if pointerY > bottom - effZone then
    let depth := min (effZone * 3) (pointerY - (bottom - effZone))
    min maxStep (max 2 ((depth * 10 + effZone / 2) / effZone))
  else 0

/-- Clamped hit-test Y coordinate inside the unobscured prose viewport `[top + 4, bottom - 6]`. -/
def clampSelectionY (y top bottom : Int) : Int :=
  let minY := min bottom (top + 4)
  let maxY := max minY (bottom - 6)
  max minY (min maxY y)

/-- Scroll-owner transition under optional active text selection (`pinnedScroll.ts`). -/
structure SelectionScrollState where
  pinned : Bool
  top : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Layout/stream resize (`settle` / `restore` / `scrollIfPinned`): frozen while `selectingText`. -/
def onLayoutWhileSelecting (s : SelectionScrollState) (selectingText : Bool)
    (newHeight client : Nat) : SelectionScrollState :=
  if selectingText then s
  else if s.pinned then { pinned := true, top := newHeight - client }
  else s

/-- Scroll event (`onScroll`) with `selectingText` treated as reader intent and bottom-snap suppressed. -/
def onScrollWhileSelecting (s : SelectionScrollState) (intent selectingText : Bool)
    (height client newTop nearPx : Nat) : SelectionScrollState :=
  let maxT := height - client
  let t := min newTop maxT
  let prevTop := min s.top maxT
  let readerIntent := intent || selectingText
  let nextPinned :=
    if readerIntent then
      if t < prevTop then false
      else if maxT - t < nearPx then true
      else s.pinned
    else s.pinned
  let snappedTop :=
    if nextPinned && !selectingText && maxT - t > 0 then maxT else t
  { pinned := nextPinned, top := snappedTop }

end LeanUI.WebView
