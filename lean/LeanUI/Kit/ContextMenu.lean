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
  deriving Repr, BEq, Inhabited

def primaryMenuWidthPx : Int := 204
def subMenuWidthPx : Int := 208
def menuPadYPx : Int := 4
def menuRowHeightPx : Int := 28
def menuSepHeightPx : Int := 9

def panelHeightPx (items : Array MenuItem) : Int :=
  items.foldl (fun acc it => acc + (if it.isSeparator then menuSepHeightPx else menuRowHeightPx))
    (menuPadYPx * 2)

def itemOffsetYPx (items : Array MenuItem) (targetIdx : Nat) : Int := Id.run do
  let mut y : Int := menuPadYPx
  for i in [:min targetIdx items.size] do
    if let some it := items[i]? then
      y := y + (if it.isSeparator then menuSepHeightPx else menuRowHeightPx)
  return y

/-- Clamped primary menu rectangle inside `(winW, winH)` logical pixels. -/
def primaryRect (cm : ContextMenuState) (winW winH : Int) : Rect :=
  let mh := panelHeightPx cm.items
  let mx := max 4 (min cm.x (max 4 (winW - primaryMenuWidthPx - 4)))
  let my := max 4 (min cm.y (max 4 (winH - mh - 4)))
  ⟨mx, my, primaryMenuWidthPx, mh⟩

/-- Clamped secondary submenu rectangle when `cm.subOpen` points to a non-empty submenu. -/
def secondaryRect (cm : ContextMenuState) (winW winH : Int) : Option Rect := do
  let pIdx ← cm.subOpen
  let parent ← cm.items[pIdx]?
  if parent.submenu.isEmpty then none
  else
    let r := primaryRect cm winW winH
    let sh := panelHeightPx parent.submenu
    let sx :=
      if r.right + 2 + subMenuWidthPx ≤ winW - 4 then r.right + 2
      else max 4 (r.x - subMenuWidthPx - 2)
    let sy := max 4 (min (r.y + itemOffsetYPx cm.items pIdx - menuPadYPx) (max 4 (winH - sh - 4)))
    some ⟨sx, sy, subMenuWidthPx, sh⟩

/-- Clamped tertiary submenu rectangle when `cm.sub2Open` points to a non-empty submenu. -/
def tertiaryRect (cm : ContextMenuState) (winW winH : Int) : Option Rect := do
  let pIdx ← cm.subOpen
  let parent ← cm.items[pIdx]?
  let sIdx ← cm.sub2Open
  let subParent ← parent.submenu[sIdx]?
  if subParent.submenu.isEmpty then none
  else
    let sr ← secondaryRect cm winW winH
    let mr := primaryRect cm winW winH
    let sh := panelHeightPx subParent.submenu
    let preferRight := sr.x ≥ mr.x
    let rightX := sr.right + 2
    let leftX := sr.x - subMenuWidthPx - 2
    let sx :=
      if preferRight then
        if rightX + subMenuWidthPx ≤ winW - 4 then rightX else max 4 leftX
      else
        if leftX ≥ 4 then leftX else min (max 4 (winW - subMenuWidthPx - 4)) rightX
    let sy := max 4 (min (sr.y + itemOffsetYPx parent.submenu sIdx - menuPadYPx) (max 4 (winH - sh - 4)))
    some ⟨sx, sy, subMenuWidthPx, sh⟩

private def hitPanelAt (r : Rect) (items : Array MenuItem) (lx ly : Int) : Option Nat := Id.run do
  if !r.contains lx ly then return none
  let relY := ly - (r.y + menuPadYPx)
  if relY < 0 then return none
  let mut cur : Int := 0
  for i in [:items.size] do
    if let some it := items[i]? then
      let ih : Int := if it.isSeparator then menuSepHeightPx else menuRowHeightPx
      if relY < cur + ih then
        return if it.isSeparator || it.disabled then none else some i
      cur := cur + ih
  return none

def hitPrimaryAt (cm : ContextMenuState) (winW winH lx ly : Int) : Option Nat :=
  hitPanelAt (primaryRect cm winW winH) cm.items lx ly

def hitSecondaryAt (cm : ContextMenuState) (winW winH lx ly : Int) : Option Nat := do
  let pIdx ← cm.subOpen
  let parent ← cm.items[pIdx]?
  let sr ← secondaryRect cm winW winH
  hitPanelAt sr parent.submenu lx ly

def hitTertiaryAt (cm : ContextMenuState) (winW winH lx ly : Int) : Option Nat := do
  let pIdx ← cm.subOpen
  let parent ← cm.items[pIdx]?
  let sIdx ← cm.sub2Open
  let subParent ← parent.submenu[sIdx]?
  let s2r ← tertiaryRect cm winW winH
  hitPanelAt s2r subParent.submenu lx ly

/-- Update hover + open submenus as the pointer moves to logical `(lx, ly)`. -/
def onPointerMove (cm : ContextMenuState) (winW winH lx ly : Int) : ContextMenuState :=
  if let some idx2 := hitTertiaryAt cm winW winH lx ly then
    { cm with sub2Hovered := some idx2, inSub := true, inSub2 := true }
  else if (tertiaryRect cm winW winH).any (·.contains lx ly) then
    { cm with sub2Hovered := none, inSub := true, inSub2 := true }
  else if let some idx1 := hitSecondaryAt cm winW winH lx ly then
    let hasSub2 := match cm.subOpen.bind (cm.items[·]?) |>.bind (·.submenu[idx1]?) with
      | some it => !it.submenu.isEmpty
      | none => false
    { cm with
      subHovered := some idx1,
      sub2Open := if hasSub2 then some idx1 else none,
      sub2Hovered := none,
      inSub := true,
      inSub2 := false }
  else if (secondaryRect cm winW winH).any (·.contains lx ly) then
    { cm with subHovered := none, inSub := true, inSub2 := false }
  else if let some idx0 := hitPrimaryAt cm winW winH lx ly then
    let hasSub1 := match cm.items[idx0]? with
      | some it => !it.submenu.isEmpty
      | none => false
    { cm with
      hovered := some idx0,
      subOpen := if hasSub1 then some idx0 else none,
      subHovered := none,
      sub2Open := none,
      sub2Hovered := none,
      inSub := false,
      inSub2 := false }
  else
    { cm with hovered := none, inSub := false, inSub2 := false }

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
        (some { cm with subHovered := some idx1, sub2Open := some idx1, inSub := true }, none)
      else
        (none, some it)
    | none => (some cm, none)
  else if (secondaryRect cm winW winH).any (·.contains lx ly) then
    (some cm, none)
  else if let some idx0 := hitPrimaryAt cm winW winH lx ly then
    match cm.items[idx0]? with
    | some it =>
      if !it.submenu.isEmpty then
        (some { cm with hovered := some idx0, subOpen := some idx0, subHovered := none, sub2Open := none }, none)
      else
        (none, some it)
    | none => (some cm, none)
  else if (primaryRect cm winW winH).contains lx ly then
    (some cm, none)
  else
    (none, none)

private def isSelectable (it : MenuItem) : Bool :=
  !it.isSeparator && !it.disabled

private def firstSelectableIdx (items : Array MenuItem) : Option Nat :=
  items.findIdx? isSelectable

private def lastSelectableIdx (items : Array MenuItem) : Option Nat := Id.run do
  let mut res : Option Nat := none
  for i in [:items.size] do
    if let some it := items[i]? then
      if isSelectable it then res := some i
  return res

private def stepSelectableIdx (items : Array MenuItem) (cur : Option Nat) (up : Bool) : Option Nat := Id.run do
  let valid := (List.range items.size).filter fun i =>
    match items[i]? with | some it => isSelectable it | none => false
  if valid.isEmpty then return none
  let vArr := valid.toArray
  match cur.bind (fun c => vArr.findIdx? (· == c)) with
  | none => return if up then vArr[vArr.size - 1]? else vArr[0]?
  | some pos =>
    let nextPos := (pos + (if up then vArr.size - 1 else 1)) % vArr.size
    return vArr[nextPos]?

/-- Pure keyboard navigation step (`Escape`, `Left`, `Right`, `Up`, `Down`, `Home`, `End`, `Return`). -/
def onKey (cm : ContextMenuState) (sym : UInt32) : Option ContextMenuState × Option MenuItem :=
  if sym == 0xff1b then (none, none)
  else if sym == 0xff51 then -- Left
    if cm.inSub2 || cm.sub2Open.isSome then
      (some { cm with
        subHovered := cm.subHovered.orElse (fun _ => cm.sub2Open),
        sub2Open := none, sub2Hovered := none, inSub := true, inSub2 := false }, none)
    else if cm.inSub || cm.subOpen.isSome then
      (some { cm with
        hovered := cm.hovered.orElse (fun _ => cm.subOpen),
        subOpen := none, subHovered := none, sub2Open := none, sub2Hovered := none,
        inSub := false, inSub2 := false }, none)
    else (some cm, none)
  else if sym == 0xff53 then -- Right
    if cm.inSub && !cm.inSub2 then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.subHovered.bind (p.submenu[·]?)) with
      | some subIt =>
        if !subIt.submenu.isEmpty then
          (some { cm with sub2Open := cm.subHovered, inSub2 := true, sub2Hovered := firstSelectableIdx subIt.submenu }, none)
        else (some cm, none)
      | none => (some cm, none)
    else if !cm.inSub then
      match cm.hovered.bind (cm.items[·]?) with
      | some it =>
        if !it.submenu.isEmpty then
          (some { cm with
            subOpen := cm.hovered, inSub := true, inSub2 := false,
            subHovered := firstSelectableIdx it.submenu, sub2Open := none, sub2Hovered := none }, none)
        else (some cm, none)
      | none => (some cm, none)
    else (some cm, none)
  else if sym == 0xff52 || sym == 0xff97 || sym == 0xff54 || sym == 0xff99 then -- Up / Down
    let up := sym == 0xff52 || sym == 0xff97
    if cm.inSub2 then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.sub2Open.bind (p.submenu[·]?)) with
      | some subParent =>
        (some { cm with sub2Hovered := stepSelectableIdx subParent.submenu cm.sub2Hovered up }, none)
      | none => (some { cm with inSub2 := false }, none)
    else if cm.inSub then
      match cm.subOpen.bind (cm.items[·]?) with
      | some parent =>
        let nextSubHov := stepSelectableIdx parent.submenu cm.subHovered up
        (some { cm with subHovered := nextSubHov, sub2Open := none, sub2Hovered := none }, none)
      | none => (some { cm with inSub := false }, none)
    else
      let nextHov := stepSelectableIdx cm.items cm.hovered up
      (some { cm with hovered := nextHov, subOpen := none, subHovered := none, sub2Open := none, sub2Hovered := none }, none)
  else if sym == 0xff50 || sym == 0xff57 then -- Home / End
    let pick := if sym == 0xff50 then firstSelectableIdx else lastSelectableIdx
    if cm.inSub2 then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.sub2Open.bind (p.submenu[·]?)) with
      | some subParent => (some { cm with sub2Hovered := pick subParent.submenu }, none)
      | none => (some cm, none)
    else if cm.inSub then
      match cm.subOpen.bind (cm.items[·]?) with
      | some parent => (some { cm with subHovered := pick parent.submenu, sub2Open := none, sub2Hovered := none }, none)
      | none => (some cm, none)
    else
      (some { cm with hovered := pick cm.items, subOpen := none, subHovered := none, sub2Open := none, sub2Hovered := none }, none)
  else if sym == 0xff0d || sym == 0xff8d then -- Return
    if cm.inSub2 then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.sub2Open.bind (p.submenu[·]?))
          |>.bind (fun sp => cm.sub2Hovered.bind (sp.submenu[·]?)) with
      | some leaf => if isSelectable leaf then (none, some leaf) else (some cm, none)
      | none => (some cm, none)
    else if cm.inSub then
      match cm.subOpen.bind (cm.items[·]?) |>.bind (fun p => cm.subHovered.bind (p.submenu[·]?)) with
      | some subIt =>
        if !isSelectable subIt then (some cm, none)
        else if !subIt.submenu.isEmpty then
          (some { cm with sub2Open := cm.subHovered, inSub2 := true, sub2Hovered := firstSelectableIdx subIt.submenu }, none)
        else (none, some subIt)
      | none => (some cm, none)
    else
      match cm.hovered.bind (cm.items[·]?) with
      | some it =>
        if !isSelectable it then (some cm, none)
        else if !it.submenu.isEmpty then
          (some { cm with
            subOpen := cm.hovered, inSub := true, inSub2 := false,
            subHovered := firstSelectableIdx it.submenu, sub2Open := none, sub2Hovered := none }, none)
        else (none, some it)
      | none => (some cm, none)
  else (some cm, none)

/-- Build a declarative `WidgetNode` for one menu panel (`r.w × r.h` logical px), fully adaptive
to both Dark and Light `LeanUI.Theme` palettes. -/
def buildMenuPanelWidget (theme : LeanUI.Theme) (r : Rect) (items : Array MenuItem)
    (hovered : Option Nat) (baseHitId : Option Nat := none) : WidgetNode :=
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
  WidgetNode.box
    (BoxStyle.col 0
      |>.withPadding (Edges.xy (pxToSub 4) (pxToSub menuPadYPx.toNat))
      |>.withFixedSize (pxToSub r.w.toNat) (pxToSub r.h.toNat)
      |>.withBg panelBg
      |>.withRadius (pxToSub 10)
      |>.withBorder theme.borderWidth pal.border
      |>.withShadow sh)
    rows

/-- Collect `(rect, WidgetNode)` panels for the primary menu and any open secondary/tertiary submenus. -/
def buildContextMenuPanels (theme : LeanUI.Theme) (cm : ContextMenuState) (winW winH : Int)
    (baseHitId : Nat := 850000) : List (Rect × WidgetNode) :=
  let r0 := primaryRect cm winW winH
  let p0 := buildMenuPanelWidget theme r0 cm.items (cm.hovered.orElse fun _ => cm.subOpen) (some baseHitId)
  let sub1 : List (Rect × WidgetNode) :=
    match secondaryRect cm winW winH, cm.subOpen.bind (cm.items[·]?) with
    | some r1, some parent =>
      let p1 := buildMenuPanelWidget theme r1 parent.submenu
        (cm.subHovered.orElse fun _ => cm.sub2Open) (some (baseHitId + 1000))
      let sub2 : List (Rect × WidgetNode) :=
        match tertiaryRect cm winW winH, cm.sub2Open.bind (parent.submenu[·]?) with
        | some r2, some subParent =>
          [(r2, buildMenuPanelWidget theme r2 subParent.submenu cm.sub2Hovered (some (baseHitId + 2000)))]
        | _, _ => []
      (r1, p1) :: sub2
    | _, _ => []
  (r0, p0) :: sub1

end LeanUI.Kit.ContextMenu
