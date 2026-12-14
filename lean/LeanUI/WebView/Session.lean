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
end LeanUI.WebView
