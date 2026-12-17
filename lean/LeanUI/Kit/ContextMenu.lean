import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Kit.Theme
import LeanUI.Kit.Icons
/-!
# LeanUI.Kit.ContextMenu — Clamped Multi-Level Context Menu Adaptive to Dark & Light (`0` FFI)

Pure 3-level cascading floating context menu (`MenuItem` + `ContextMenuState`) shared across Orb,
Scribe, Folio Photos, and Fuji Bridge:
- Clamps primary, secondary (`Move to ▸`), and tertiary submenus inside `(winW, winH)` with
  automatic left/right flip when near the right window edge.
- Adapts cleanly to **both Dark and Light modes** via `theme.palette.elevatedSurface`, `1px`
  `theme.palette.border`, soft elevation shadow, `28px` rows with `7px` hover highlight, `9px`
  separators, leading `14px` vector icons, trailing shortcut hints or submenu chevrons, and
  semantic danger tint (`#F87171` Dark / `#DC2626` Light).
- Full keyboard navigation (`Up`, `Down`, `Left`, `Right`, `Home`, `End`, `Return`, `Escape`).
-/
namespace LeanUI.Kit.ContextMenu

open LeanUI
open LeanUI.Kit.Theme
open LeanUI.Kit.Icons

/-- One context-menu entry (action row, separator, or cascading submenu parent). -/
structure MenuItem where
  id : String := ""
  label : String := ""
  icon : String := ""
  shortcut : String := ""
  danger : Bool := false
  disabled : Bool := false
  checked : Bool := false
  isSeparator : Bool := false
  submenu : Array MenuItem := #[]
  deriving Repr, BEq, Inhabited

namespace MenuItem

@[inline] def separator : MenuItem := { isSeparator := true }

@[inline] def action (id label : String) (icon : String := "") (shortcut : String := "")
    (danger : Bool := false) (disabled : Bool := false) (checked : Bool := false) : MenuItem :=
  { id, label, icon, shortcut, danger, disabled, checked }

@[inline] def folderSubmenu (id label : String) (children : Array MenuItem)
    (icon : String := "folder") : MenuItem :=
  { id, label, icon, submenu := children }

end MenuItem

/-- Open cascading context menu state in logical pixels. -/
structure ContextMenuState where
  x : Int
  y : Int
  items : Array MenuItem
  hovered : Option Nat := none
  subOpen : Option Nat := none
  subHovered : Option Nat := none
  sub2Open : Option Nat := none
  sub2Hovered : Option Nat := none
  inSub : Bool := false
  inSub2 : Bool := false
  scrollPrimaryPx : Int := 0
  scrollSecondaryPx : Int := 0
  scrollTertiaryPx : Int := 0
  manualScrollPrimary : Bool := false
  manualScrollSecondary : Bool := false
  manualScrollTertiary : Bool := false
  navAnchor : Option Nat := none
  subNavAnchor : Option Nat := none
  sub2NavAnchor : Option Nat := none
  deriving Repr, BEq, Inhabited

def primaryMenuWidthPx : Int := 204
def subMenuWidthPx : Int := 208
def menuPadYPx : Int := 4
def menuRowHeightPx : Int := 28
def menuSepHeightPx : Int := 9

@[inline] def menuItemHeightPx (it : MenuItem) : Int :=
  if it.isSeparator then menuSepHeightPx else menuRowHeightPx

def panelHeightPx (items : Array MenuItem) : Int :=
  items.foldl (fun acc it => acc + menuItemHeightPx it) (menuPadYPx * 2)

/-- Maximum height available for a context-menu panel inside a `winH`-tall window (`4px` margin each side). -/
@[inline] def maxMenuPanelHeightPx (winH : Int) : Int :=
  max 0 (winH - 8)

/-- Viewport-clamped height of a menu panel (`W7-3` cure: prevents tall panels from extending past `winH - 4`). -/
@[inline] def clampedPanelHeightPx (items : Array MenuItem) (winH : Int) : Int :=
  min (panelHeightPx items) (maxMenuPanelHeightPx winH)

def itemOffsetYPxAux (acc : Int) : List MenuItem → Nat → Int
  | [], _ => acc
  | _, 0 => acc
  | it :: rest, k + 1 => itemOffsetYPxAux (acc + menuItemHeightPx it) rest k

def itemOffsetYPx (items : Array MenuItem) (targetIdx : Nat) : Int :=
  itemOffsetYPxAux menuPadYPx items.toList targetIdx

/-- Compute clamped vertical scroll offset (`≥ 0`) for an overflow menu panel, auto-revealing `focusIdx`
when `manualScroll = false` (keyboard / initial focus) without snapping back after manual wheel scrolling (`0px`). -/
def panelScrollYPx (items : Array MenuItem) (panelH storedScrollPx : Int)
    (focusIdx : Option Nat) (manualScroll : Bool := false) : Int :=
  let fullH := panelHeightPx items
  if fullH ≤ panelH then 0
  else
    let innerH := max 1 (panelH - menuPadYPx * 2)
    let contentH := max 0 (fullH - menuPadYPx * 2)
    let maxScroll := max 0 (contentH - innerH)
    let base := max 0 (min storedScrollPx maxScroll)
    if manualScroll then base
    else match focusIdx with
      | none => base
      | some idx =>
        match items[idx]? with
        | none => base
        | some it =>
          let rowTop := itemOffsetYPx items idx - menuPadYPx
          let rowH := menuItemHeightPx it
          let revealed :=
            if rowTop < base then rowTop
            else if rowTop + rowH > base + innerH then min rowTop (rowTop + rowH - innerH)
            else base
          max 0 (min revealed maxScroll)

/-- Clamped primary menu rectangle inside `(winW, winH)` logical pixels. -/
def primaryRect (cm : ContextMenuState) (winW winH : Int) : Rect :=
  let mh := clampedPanelHeightPx cm.items winH
  let mx := max 4 (min cm.x (max 4 (winW - primaryMenuWidthPx - 4)))
  let my := max 4 (min cm.y (max 4 (winH - mh - 4)))
  ⟨mx, my, primaryMenuWidthPx, mh⟩

@[inline] def primaryScrollYPx (cm : ContextMenuState) (winW winH : Int) : Int :=
  let r := primaryRect cm winW winH
  panelScrollYPx cm.items r.h cm.scrollPrimaryPx
    (cm.hovered.orElse fun _ => cm.subOpen) cm.manualScrollPrimary

/-- Clamped secondary submenu rectangle when `cm.subOpen` points to a visible non-empty submenu row. -/
def secondaryRect (cm : ContextMenuState) (winW winH : Int) : Option Rect := do
  let pIdx ← cm.subOpen
  let parent ← cm.items[pIdx]?
  if parent.submenu.isEmpty then none
  else
    let r := primaryRect cm winW winH
    let pScroll := primaryScrollYPx cm winW winH
    let rowTop := itemOffsetYPx cm.items pIdx - pScroll
    let rowBot := rowTop + menuItemHeightPx parent
    let innerTop := menuPadYPx
    let innerBot := r.h - menuPadYPx
    if rowBot ≤ innerTop || rowTop ≥ innerBot then none
    else
      let sh := clampedPanelHeightPx parent.submenu winH
      let sx :=
        if r.right + 2 + subMenuWidthPx ≤ winW - 4 then r.right + 2
        else max 4 (r.x - subMenuWidthPx - 2)
      let sy := max 4 (min (r.y + rowTop - menuPadYPx) (max 4 (winH - sh - 4)))
      some ⟨sx, sy, subMenuWidthPx, sh⟩

@[inline] def secondaryScrollYPx (cm : ContextMenuState) (winW winH : Int) : Int :=
  match secondaryRect cm winW winH, cm.subOpen.bind (cm.items[·]?) with
  | some sr, some parent =>
    panelScrollYPx parent.submenu sr.h cm.scrollSecondaryPx
      (cm.subHovered.orElse fun _ => cm.sub2Open) cm.manualScrollSecondary
  | _, _ => 0

/-- Clamped tertiary submenu rectangle when `cm.sub2Open` points to a visible non-empty submenu row. -/
def tertiaryRect (cm : ContextMenuState) (winW winH : Int) : Option Rect := do
  let pIdx ← cm.subOpen
  let parent ← cm.items[pIdx]?
  let sIdx ← cm.sub2Open
  let subParent ← parent.submenu[sIdx]?
  if subParent.submenu.isEmpty then none
  else
    let sr ← secondaryRect cm winW winH
    let sScroll := secondaryScrollYPx cm winW winH
    let rowTop := itemOffsetYPx parent.submenu sIdx - sScroll
    let rowBot := rowTop + menuItemHeightPx subParent
    let innerTop := menuPadYPx
    let innerBot := sr.h - menuPadYPx
    if rowBot ≤ innerTop || rowTop ≥ innerBot then none
    else
      let mr := primaryRect cm winW winH
      let sh := clampedPanelHeightPx subParent.submenu winH
      let preferRight := sr.x ≥ mr.x
      let rightX := sr.right + 2
      let leftX := sr.x - subMenuWidthPx - 2
      let sx :=
        if preferRight then
          if rightX + subMenuWidthPx ≤ winW - 4 then rightX else max 4 leftX
        else
          if leftX ≥ 4 then leftX else min (max 4 (winW - subMenuWidthPx - 4)) rightX
      let sy := max 4 (min (sr.y + rowTop - menuPadYPx) (max 4 (winH - sh - 4)))
      some ⟨sx, sy, subMenuWidthPx, sh⟩

@[inline] def tertiaryScrollYPx (cm : ContextMenuState) (winW winH : Int) : Int :=
  match tertiaryRect cm winW winH,
      cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.sub2Open.bind (p.submenu[·]?)) with
  | some s2r, some subParent =>
    panelScrollYPx subParent.submenu s2r.h cm.scrollTertiaryPx
      cm.sub2Hovered cm.manualScrollTertiary
  | _, _ => 0

def hitPanelRowsAux (relY cur : Int) (idx : Nat) : List MenuItem → Option Nat
  | [] => none
  | it :: rest =>
    let ih := menuItemHeightPx it
    if relY < cur + ih then
      if it.isSeparator || it.disabled then none else some idx
    else
      hitPanelRowsAux relY (cur + ih) (idx + 1) rest

private def hitPanelAt (r : Rect) (items : Array MenuItem) (scrollYPx lx ly : Int) : Option Nat :=
  if !r.contains lx ly then none
  else
    let innerTop := r.y + menuPadYPx
    let innerBot := r.bottom - menuPadYPx
    if ly < innerTop || ly ≥ innerBot then none
    else
      let relY := (ly - innerTop) + scrollYPx
      if relY < 0 then none else hitPanelRowsAux relY 0 0 items.toList

def hitPrimaryAt (cm : ContextMenuState) (winW winH lx ly : Int) : Option Nat :=
  hitPanelAt (primaryRect cm winW winH) cm.items (primaryScrollYPx cm winW winH) lx ly

def hitSecondaryAt (cm : ContextMenuState) (winW winH lx ly : Int) : Option Nat := do
  let pIdx ← cm.subOpen
  let parent ← cm.items[pIdx]?
  let sr ← secondaryRect cm winW winH
  hitPanelAt sr parent.submenu (secondaryScrollYPx cm winW winH) lx ly

def hitTertiaryAt (cm : ContextMenuState) (winW winH lx ly : Int) : Option Nat := do
  let pIdx ← cm.subOpen
  let parent ← cm.items[pIdx]?
  let sIdx ← cm.sub2Open
  let subParent ← parent.submenu[sIdx]?
  let s2r ← tertiaryRect cm winW winH
  hitPanelAt s2r subParent.submenu (tertiaryScrollYPx cm winW winH) lx ly

/-- Scroll an overflow context-menu panel physically containing `(lx, ly)` (`r2 -> r1 -> r0`, ignoring
wheel events outside all open panels) by `dySub` (`SubPx`) with symmetric `Int.tdiv` step (`Quorum P2-17, P2-18, Muse F4`). -/
def onScroll (cm : ContextMenuState) (winW winH lx ly dySub : Int) : ContextMenuState :=
  if dySub == 0 then cm
  else
    let deltaPx : Int :=
      let d := Int.tdiv dySub (Int.ofNat subPerPx)
      if d != 0 then d else if dySub > 0 then 14 else -14
    let stepPanel (items : Array MenuItem) (r : Rect) (curEff : Int) : Int :=
      let fullH := panelHeightPx items
      if fullH ≤ r.h then 0
      else
        let innerH := max 1 (r.h - menuPadYPx * 2)
        let maxS := max 0 ((fullH - menuPadYPx * 2) - innerH)
        max 0 (min maxS (curEff + deltaPx))
    let r0 := primaryRect cm winW winH
    let s0 := primaryScrollYPx cm winW winH
    let r1? := secondaryRect cm winW winH
    let p1? := cm.subOpen.bind (cm.items[·]?)
    let r2? := tertiaryRect cm winW winH
    let p2? := p1?.bind (fun p => cm.sub2Open.bind (p.submenu[·]?))
    match r2?, p2? with
    | some r2, some sp =>
      if r2.contains lx ly then
        let next2 := stepPanel sp.submenu r2 (tertiaryScrollYPx cm winW winH)
        { cm with scrollTertiaryPx := next2, manualScrollTertiary := true }
      else
        match r1?, p1? with
        | some r1, some p =>
          if r1.contains lx ly then
            let next1 := stepPanel p.submenu r1 (secondaryScrollYPx cm winW winH)
            { cm with scrollSecondaryPx := next1, manualScrollSecondary := true }
          else if r0.contains lx ly then
            let next0 := stepPanel cm.items r0 s0
            { cm with scrollPrimaryPx := next0, manualScrollPrimary := true }
          else cm
        | _, _ =>
          if r0.contains lx ly then
            let next0 := stepPanel cm.items r0 s0
            { cm with scrollPrimaryPx := next0, manualScrollPrimary := true }
          else cm
    | _, _ =>
      match r1?, p1? with
      | some r1, some p =>
        if r1.contains lx ly then
          let next1 := stepPanel p.submenu r1 (secondaryScrollYPx cm winW winH)
          { cm with scrollSecondaryPx := next1, manualScrollSecondary := true }
        else if r0.contains lx ly then
          let next0 := stepPanel cm.items r0 s0
          { cm with scrollPrimaryPx := next0, manualScrollPrimary := true }
        else cm
      | _, _ =>
        if r0.contains lx ly then
          let next0 := stepPanel cm.items r0 s0
          { cm with scrollPrimaryPx := next0, manualScrollPrimary := true }
        else cm

/-- Update hover + open submenus as the pointer moves to logical `(lx, ly)`, locking current
panel scroll positions so hover never causes keyboard-scrolled panels to jump (`Quorum P2-16, P2-20`). -/
def onPointerMove (cm : ContextMenuState) (winW winH lx ly : Int) : ContextMenuState :=
  let s0 := primaryScrollYPx cm winW winH
  let s1 := secondaryScrollYPx cm winW winH
  let s2 := tertiaryScrollYPx cm winW winH
  if let some idx2 := hitTertiaryAt cm winW winH lx ly then
    { cm with
      sub2Hovered := some idx2
      sub2NavAnchor := some idx2
      scrollTertiaryPx := s2
      manualScrollTertiary := true
      inSub := true
      inSub2 := true }
  else if (tertiaryRect cm winW winH).any (·.contains lx ly) then
    { cm with
      sub2Hovered := none
      scrollTertiaryPx := s2
      manualScrollTertiary := true
      inSub := true
      inSub2 := true }
  else if let some idx1 := hitSecondaryAt cm winW winH lx ly then
    let hasSub2 := match cm.subOpen.bind (cm.items[·]?) |>.bind (·.submenu[idx1]?) with
      | some it => !it.submenu.isEmpty
      | none => false
    let keepSub2 := hasSub2 && cm.sub2Open == some idx1
    { cm with
      subHovered := some idx1
      subNavAnchor := some idx1
      sub2Open := if hasSub2 then some idx1 else none
      sub2Hovered := none
      sub2NavAnchor := if keepSub2 then cm.sub2NavAnchor else none
      scrollSecondaryPx := s1
      manualScrollSecondary := true
      scrollTertiaryPx := if keepSub2 then s2 else 0
      manualScrollTertiary := keepSub2 && cm.manualScrollTertiary
      inSub := true
      inSub2 := false }
  else if (secondaryRect cm winW winH).any (·.contains lx ly) then
    { cm with
      subHovered := none
      scrollSecondaryPx := s1
      manualScrollSecondary := true
      inSub := true
      inSub2 := false }
  else if let some idx0 := hitPrimaryAt cm winW winH lx ly then
    let hasSub1 := match cm.items[idx0]? with
      | some it => !it.submenu.isEmpty
      | none => false
    let keepSub1 := hasSub1 && cm.subOpen == some idx0
    { cm with
      hovered := some idx0
      navAnchor := some idx0
      subOpen := if hasSub1 then some idx0 else none
      subHovered := none
      subNavAnchor := if keepSub1 then cm.subNavAnchor else none
      sub2Open := none
      sub2Hovered := none
      sub2NavAnchor := none
      scrollPrimaryPx := s0
      manualScrollPrimary := true
      scrollSecondaryPx := if keepSub1 then s1 else 0
      manualScrollSecondary := keepSub1 && cm.manualScrollSecondary
      scrollTertiaryPx := 0
      manualScrollTertiary := false
      inSub := false
      inSub2 := false }
  else
    { cm with
      hovered := none
      scrollPrimaryPx := s0
      manualScrollPrimary := true
      inSub := false
      inSub2 := false }

/-- Handle a primary/secondary click at logical `(lx, ly)`: returns `(nextMenu?, activatedItem?)`.
Clicking outside all open panels dismisses the menu (`(none, none)`). -/
def onPointerClick (cm : ContextMenuState) (winW winH lx ly : Int) :
    Option ContextMenuState × Option MenuItem :=
  if let some idx2 := hitTertiaryAt cm winW winH lx ly then
    let leaf := cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.sub2Open.bind (p.submenu[·]?))
      |>.bind (·.submenu[idx2]?)
    (none, leaf)
  else if (tertiaryRect cm winW winH).any (·.contains lx ly) then
    (some cm, none)
  else if let some idx1 := hitSecondaryAt cm winW winH lx ly then
    match cm.subOpen.bind (cm.items[·]?) |>.bind (·.submenu[idx1]?) with
    | some it =>
      if !it.submenu.isEmpty then
        let next : ContextMenuState := {
          cm with
          subHovered := some idx1
          subNavAnchor := some idx1
          sub2Open := some idx1
          sub2NavAnchor := none
          scrollTertiaryPx := 0
          manualScrollTertiary := false
          inSub := true
        }
        (some next, none)
      else
        (none, some it)
    | none => (some cm, none)
  else if (secondaryRect cm winW winH).any (·.contains lx ly) then
    (some cm, none)
  else if let some idx0 := hitPrimaryAt cm winW winH lx ly then
    match cm.items[idx0]? with
    | some it =>
      if !it.submenu.isEmpty then
        let next : ContextMenuState := {
          cm with
          hovered := some idx0
          navAnchor := some idx0
          subOpen := some idx0
          subHovered := none
          subNavAnchor := none
          sub2Open := none
          sub2Hovered := none
          sub2NavAnchor := none
          scrollSecondaryPx := 0
          manualScrollSecondary := false
          scrollTertiaryPx := 0
          manualScrollTertiary := false
        }
        (some next, none)
      else
        (none, some it)
    | none => (some cm, none)
  else if (primaryRect cm winW winH).contains lx ly then
    (some cm, none)
  else
    (none, none)

private def isSelectable (it : MenuItem) : Bool :=
  !it.isSeparator && !it.disabled

private def firstSelectableIdxAux (idx : Nat) : List MenuItem → Option Nat
  | [] => none
  | it :: rest => if isSelectable it then some idx else firstSelectableIdxAux (idx + 1) rest

private def firstSelectableIdx (items : Array MenuItem) : Option Nat :=
  firstSelectableIdxAux 0 items.toList

private def lastSelectableIdxAux (idx : Nat) (best : Option Nat) : List MenuItem → Option Nat
  | [] => best
  | it :: rest =>
    lastSelectableIdxAux (idx + 1) (if isSelectable it then some idx else best) rest

private def lastSelectableIdx (items : Array MenuItem) : Option Nat :=
  lastSelectableIdxAux 0 none items.toList

private def selectableIndicesAux (idx : Nat) : List MenuItem → List Nat
  | [] => []
  | it :: rest =>
    if isSelectable it then idx :: selectableIndicesAux (idx + 1) rest
    else selectableIndicesAux (idx + 1) rest

private def findNatPosAux (target pos : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if x == target then some pos else findNatPosAux target (pos + 1) xs

private def stepSelectableIdx (items : Array MenuItem) (cur : Option Nat) (up : Bool) : Option Nat :=
  let valid := selectableIndicesAux 0 items.toList
  match valid with
  | [] => none
  | first :: _ =>
    let len := valid.length
    match cur.bind (fun c => findNatPosAux c 0 valid) with
    | none => if up then valid[len - 1]? else some first
    | some pos =>
      let nextPos := (pos + (if up then len - 1 else 1)) % len
      valid[nextPos]?

/-- Pure keyboard navigation step (`Escape`, `Left`, `Right`, `Up`, `Down`, `Home`, `End`, `Return`). -/
def onKey (cm : ContextMenuState) (sym : UInt32) : Option ContextMenuState × Option MenuItem :=
  let priAnchor := cm.hovered.orElse (fun _ => cm.navAnchor.orElse (fun _ => cm.subOpen))
  let subAnchor := cm.subHovered.orElse (fun _ => cm.subNavAnchor.orElse (fun _ => cm.sub2Open))
  let sub2Anchor := cm.sub2Hovered.orElse (fun _ => cm.sub2NavAnchor)
  if sym == 0xff1b then (none, none)
  else if sym == 0xff51 then -- Left
    if cm.inSub2 || cm.sub2Open.isSome then
      let backHov := cm.subHovered.orElse (fun _ => cm.sub2Open.orElse (fun _ => cm.subNavAnchor))
      let next : ContextMenuState := {
        cm with
        subHovered := backHov
        subNavAnchor := backHov
        sub2Open := none
        sub2Hovered := none
        sub2NavAnchor := none
        scrollTertiaryPx := 0
        manualScrollTertiary := false
        manualScrollSecondary := false
        inSub := true
        inSub2 := false
      }
      (some next, none)
    else if cm.inSub || cm.subOpen.isSome then
      let backHov := cm.hovered.orElse (fun _ => cm.subOpen.orElse (fun _ => cm.navAnchor))
      let next : ContextMenuState := {
        cm with
        hovered := backHov
        navAnchor := backHov
        subOpen := none
        subHovered := none
        subNavAnchor := none
        sub2Open := none
        sub2Hovered := none
        sub2NavAnchor := none
        scrollSecondaryPx := 0
        manualScrollSecondary := false
        scrollTertiaryPx := 0
        manualScrollTertiary := false
        manualScrollPrimary := false
        inSub := false
        inSub2 := false
      }
      (some next, none)
    else (some cm, none)
  else if sym == 0xff53 then -- Right
    if cm.inSub && !cm.inSub2 then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => subAnchor.bind (p.submenu[·]?)) with
      | some subIt =>
        if !subIt.submenu.isEmpty then
          let first2 := firstSelectableIdx subIt.submenu
          let next : ContextMenuState := {
            cm with
            subHovered := subAnchor
            subNavAnchor := subAnchor
            sub2Open := subAnchor
            inSub2 := true
            scrollTertiaryPx := 0
            manualScrollTertiary := false
            sub2Hovered := first2
            sub2NavAnchor := first2
          }
          (some next, none)
        else (some cm, none)
      | none => (some cm, none)
    else if !cm.inSub then
      match priAnchor.bind (cm.items[·]?) with
      | some it =>
        if !it.submenu.isEmpty then
          let first1 := firstSelectableIdx it.submenu
          let next : ContextMenuState := {
            cm with
            hovered := priAnchor
            navAnchor := priAnchor
            subOpen := priAnchor
            inSub := true
            inSub2 := false
            scrollSecondaryPx := 0
            manualScrollSecondary := false
            scrollTertiaryPx := 0
            manualScrollTertiary := false
            subHovered := first1
            subNavAnchor := first1
            sub2Open := none
            sub2Hovered := none
            sub2NavAnchor := none
          }
          (some next, none)
        else (some cm, none)
      | none => (some cm, none)
    else (some cm, none)
  else if sym == 0xff52 || sym == 0xff97 || sym == 0xff54 || sym == 0xff99 then -- Up / Down
    let up := sym == 0xff52 || sym == 0xff97
    if cm.inSub2 then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.sub2Open.bind (p.submenu[·]?)) with
      | some subParent =>
        let next2 := stepSelectableIdx subParent.submenu sub2Anchor up
        let next : ContextMenuState := {
          cm with
          sub2Hovered := next2
          sub2NavAnchor := next2
          manualScrollTertiary := false
        }
        (some next, none)
      | none => (some { cm with inSub2 := false }, none)
    else if cm.inSub then
      match cm.subOpen.bind (cm.items[·]?) with
      | some parent =>
        let nextSubHov := stepSelectableIdx parent.submenu subAnchor up
        let next : ContextMenuState := {
          cm with
          subHovered := nextSubHov
          subNavAnchor := nextSubHov
          sub2Open := none
          sub2Hovered := none
          sub2NavAnchor := none
          manualScrollSecondary := false
          scrollTertiaryPx := 0
          manualScrollTertiary := false
        }
        (some next, none)
      | none => (some { cm with inSub := false }, none)
    else
      let nextHov := stepSelectableIdx cm.items priAnchor up
      let next : ContextMenuState := {
        cm with
        hovered := nextHov
        navAnchor := nextHov
        subOpen := none
        subHovered := none
        subNavAnchor := none
        sub2Open := none
        sub2Hovered := none
        sub2NavAnchor := none
        manualScrollPrimary := false
        scrollSecondaryPx := 0
        manualScrollSecondary := false
        scrollTertiaryPx := 0
        manualScrollTertiary := false
      }
      (some next, none)
  else if sym == 0xff50 || sym == 0xff57 then -- Home / End
    let pick := if sym == 0xff50 then firstSelectableIdx else lastSelectableIdx
    if cm.inSub2 then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.sub2Open.bind (p.submenu[·]?)) with
      | some subParent =>
        let p2 := pick subParent.submenu
        let next : ContextMenuState := {
          cm with
          sub2Hovered := p2
          sub2NavAnchor := p2
          manualScrollTertiary := false
        }
        (some next, none)
      | none => (some cm, none)
    else if cm.inSub then
      match cm.subOpen.bind (cm.items[·]?) with
      | some parent =>
        let p1 := pick parent.submenu
        let next : ContextMenuState := {
          cm with
          subHovered := p1
          subNavAnchor := p1
          sub2Open := none
          sub2Hovered := none
          sub2NavAnchor := none
          manualScrollSecondary := false
          scrollTertiaryPx := 0
          manualScrollTertiary := false
        }
        (some next, none)
      | none => (some cm, none)
    else
      let p0 := pick cm.items
      let next : ContextMenuState := {
        cm with
        hovered := p0
        navAnchor := p0
        subOpen := none
        subHovered := none
        subNavAnchor := none
        sub2Open := none
        sub2Hovered := none
        sub2NavAnchor := none
        manualScrollPrimary := false
        scrollSecondaryPx := 0
        manualScrollSecondary := false
        scrollTertiaryPx := 0
        manualScrollTertiary := false
      }
      (some next, none)
  else if sym == 0xff0d || sym == 0xff8d then -- Return
    if cm.inSub2 then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.sub2Open.bind (p.submenu[·]?))
          |>.bind (fun sp => sub2Anchor.bind (sp.submenu[·]?)) with
      | some leaf => if isSelectable leaf then (none, some leaf) else (some cm, none)
      | none => (some cm, none)
    else if cm.inSub then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => subAnchor.bind (p.submenu[·]?)) with
      | some subIt =>
        if !isSelectable subIt then (some cm, none)
        else if !subIt.submenu.isEmpty then
          let first2 := firstSelectableIdx subIt.submenu
          let next : ContextMenuState := {
            cm with
            subHovered := subAnchor
            subNavAnchor := subAnchor
            sub2Open := subAnchor
            inSub2 := true
            scrollTertiaryPx := 0
            manualScrollTertiary := false
            sub2Hovered := first2
            sub2NavAnchor := first2
          }
          (some next, none)
        else (none, some subIt)
      | none => (some cm, none)
    else
      match priAnchor.bind (cm.items[·]?) with
      | some it =>
        if !isSelectable it then (some cm, none)
        else if !it.submenu.isEmpty then
          let first1 := firstSelectableIdx it.submenu
          let next : ContextMenuState := {
            cm with
            hovered := priAnchor
            navAnchor := priAnchor
            subOpen := priAnchor
            inSub := true
            inSub2 := false
            scrollSecondaryPx := 0
            manualScrollSecondary := false
            scrollTertiaryPx := 0
            manualScrollTertiary := false
            subHovered := first1
            subNavAnchor := first1
            sub2Open := none
            sub2Hovered := none
            sub2NavAnchor := none
          }
          (some next, none)
        else (none, some it)
      | none => (some cm, none)
  else (some cm, none)

/-- Build a declarative `WidgetNode` for one menu panel (`r.w × r.h` logical px), fully adaptive
to both Dark and Light `LeanUI.Theme` palettes and vertically scrollable when `panelHeightPx items > r.h`. -/
def buildMenuPanelWidget (theme : LeanUI.Theme) (r : Rect) (items : Array MenuItem)
    (hovered : Option Nat) (baseHitId : Option Nat := none) (scrollYPx : Int := 0) : WidgetNode :=
  let pal := theme.palette
  let innerW := (max 32 (r.w - 8)).toNat
  let baseStyle : TextStyle := { (uiText theme pal.textPrimary) with
    sizeSub := pxToSub 12, lineHeightSub := pxToSub 18 }
  let scStyle : TextStyle := { (captionText theme pal.textMuted) with
    sizeSub := pxToSub 11, lineHeightSub := pxToSub 16 }
  let hasAnyIcons := items.any (fun it => !it.icon.isEmpty || it.checked)
  let rows : List WidgetNode := items.toList.mapIdx fun i item =>
    if item.isSeparator then
      WidgetNode.box
        (BoxStyle.row 0
          |>.withAlign .center
          |>.withPadding (Edges.xy (pxToSub 6) 0)
          |>.withFixedSize (pxToSub innerW) (pxToSub menuSepHeightPx.toNat))
        [WidgetNode.box
          (BoxStyle.row 0
            |>.withFixedSize (pxToSub (max 8 (innerW - 12))) (pxToSub 1)
            |>.withBg pal.borderSubtle) []]
    else
      let isHov := hovered == some i && !item.disabled
      let rowBg : Color :=
        if isHov then
          if theme.isDark then withAlpha pal.textPrimary 0x1A
          else withAlpha pal.textStrong 0x11
        else 0x00000000
      let fg : Color :=
        if item.disabled then pal.textFaint
        else if item.danger then (if theme.isDark then 0xF87171FF else 0xDC2626FF)
        else if isHov then pal.textStrong
        else pal.textPrimary
      let icCol : Color :=
        if item.disabled then pal.textFaint
        else if item.danger then fg
        else if isHov then pal.textPrimary
        else pal.textMuted
      let lead : List WidgetNode :=
        if !hasAnyIcons then []
        else if item.checked then [icon "check" pal.accent 13]
        else if !item.icon.isEmpty then [icon item.icon icCol 14]
        else [WidgetNode.box (BoxStyle.row 0 |>.withFixedSize (pxToSub 14) (pxToSub 14)) []]
      let trail : List WidgetNode :=
        if !item.submenu.isEmpty then
          [icon "chevron-right" pal.textMuted 11]
        else if !item.shortcut.isEmpty then
          [measuredLabel (pxToSub 16) [unshapedRun scStyle item.shortcut]]
        else []
      let hitId := baseHitId.map (· + i)
      let rawRow :=
        WidgetNode.rrect
          (BoxStyle.row (pxToSub 8)
            |>.withAlign .center
            |>.withPadding (Edges.xy (pxToSub 10) 0)
            |>.withFixedSize (pxToSub innerW) (pxToSub menuRowHeightPx.toNat))
          rowBg
          (CornerRadii.uniform (pxToSub 7))
          BorderStyle.none
          (lead ++ [measuredLabel (pxToSub 18) [unshapedRun { baseStyle with color := fg } item.label] 1] ++ trail)
          hitId
      match hitId with
      | some hid => WidgetNode.focusable hid rawRow
      | none => rawRow
  let sh : ShadowStyle := {
    offsetX := 0
    offsetY := Int.ofNat (pxToSub 6)
    blur := pxToSub 18
    spread := 0
    color := pal.shadowColor
  }
  let panelBg : Color := if theme.isDark then pal.elevatedSurface else 0xFFFFFFFA
  let fullH := panelHeightPx items
  let bodyChildren : List WidgetNode :=
    if fullH ≤ r.h then rows
    else
      let innerH : Nat := (max menuRowHeightPx (r.h - menuPadYPx * 2)).toNat
      let contentH : Nat := (max menuRowHeightPx (fullH - menuPadYPx * 2)).toNat
      let rowsBox :=
        WidgetNode.box
          (BoxStyle.col 0 |>.withFixedSize (pxToSub innerW) (pxToSub contentH))
          rows
      [WidgetNode.scrollClip
        (BoxStyle.col 0 |>.withFixedSize (pxToSub innerW) (pxToSub innerH))
        { offsetY := pxToSub (max 0 scrollYPx).toNat, showScrollbar := true }
        rowsBox
        none
        (hitTestable := false)]
  WidgetNode.box
    (BoxStyle.col 0
      |>.withPadding (Edges.xy (pxToSub 4) (pxToSub menuPadYPx.toNat))
      |>.withFixedSize (pxToSub r.w.toNat) (pxToSub r.h.toNat)
      |>.withBg panelBg
      |>.withRadius (pxToSub 10)
      |>.withBorder theme.borderWidth pal.border
      |>.withShadow sh)
    bodyChildren

/-- Collect `(rect, WidgetNode)` panels for the primary menu and any open secondary/tertiary submenus. -/
def buildContextMenuPanels (theme : LeanUI.Theme) (cm : ContextMenuState) (winW winH : Int)
    (baseHitId : Nat := 850000) : List (Rect × WidgetNode) :=
  let r0 := primaryRect cm winW winH
  let s0 := primaryScrollYPx cm winW winH
  let p0 := buildMenuPanelWidget theme r0 cm.items (cm.hovered.orElse fun _ => cm.subOpen) (some baseHitId) s0
  let sub1 : List (Rect × WidgetNode) :=
    match secondaryRect cm winW winH, cm.subOpen.bind (cm.items[·]?) with
    | some r1, some parent =>
      let s1 := secondaryScrollYPx cm winW winH
      let p1 := buildMenuPanelWidget theme r1 parent.submenu
        (cm.subHovered.orElse fun _ => cm.sub2Open) (some (baseHitId + 1000)) s1
      let sub2 : List (Rect × WidgetNode) :=
        match tertiaryRect cm winW winH, cm.sub2Open.bind (parent.submenu[·]?) with
        | some r2, some subParent =>
          let s2 := tertiaryScrollYPx cm winW winH
          [(r2, buildMenuPanelWidget theme r2 subParent.submenu cm.sub2Hovered (some (baseHitId + 2000)) s2)]
        | _, _ => []
      (r1, p1) :: sub2
    | _, _ => []
  (r0, p0) :: sub1

end LeanUI.Kit.ContextMenu
