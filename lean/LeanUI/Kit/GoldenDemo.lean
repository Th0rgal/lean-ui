import LeanUI.Kit
import LeanUI.Kit.Shaper
/-!
# `leanui-kit-goldens` — Headless Dark & Light Pixel Verification Suite for `LeanUI.Kit`

Renders 8 deterministic `--headless-golden` PNGs (4 scenes × Dark & Light) exercising every
`LeanUI.Kit` component:
1. `kit_operational_shell_{dark,light}.png`: `AppShell` (`220px` frosted `78%`/`86%` sidebar, `35px`
   aligned topbars, curved `.treeDecoration` rails, 60-step spinner, count pills, multi-selection)
   + `Toolbar` (segmented filter tabs, HarfBuzz-centered action pills, tabular `Lilex` metric badges)
   + `VirtualMasonryGrid` (aspect-preserving 2-tier `ImageBank` thumbnails + multi-select check badges).
2. `kit_context_menu_{dark,light}.png`: Active in-place `InlineRenameState` editor over a sidebar row
   + 2-level cascading `ContextMenu` (`Move to ▸` submenu) adaptive to BOTH Dark and Light modes.
3. `kit_command_palette_{dark,light}.png`: `560px` `CommandPalette` (`Cmd+K`) with underlined IME
   preedit, `Esc` badge, shortcut pills, and match footer in Dark and Light modes.
4. `kit_editorial_shell_{dark,light}.png`: `Editorial` preset (`#131110` Warm Charcoal / `#FBFAF6`
   Warm Paper) with `Michelangelus` serif display typography + `Lilex` tabular metadata.
-/
namespace LeanUI.Kit.GoldenDemo

open LeanUI
open LeanUI.Kit
open LeanUI.Kit.Theme
open LeanUI.Kit.Icons
open LeanUI.Kit.SidebarTree
open LeanUI.Kit.Toolbar
open LeanUI.Kit.ContextMenu
open LeanUI.Kit.CommandPalette
open LeanUI.Kit.Media
open LeanUI.Kit.AppShell
open LeanUI.Kit.Shaper

/-- Generate a crisp procedural photographic gradient + geometric horizon `RasterImage` for `ImageBank` testing. -/
private def mkSyntheticPhoto (w h : Nat) (skyTop skyBot ground : Color) : RasterImage := Id.run do
  let mut px := ByteArray.emptyWithCapacity (w * h * 4)
  let ch (c : Color) (shift : Nat) : Nat := (c.toNat / shift) % 256
  let lerp (a b t total : Nat) : UInt8 :=
    ((a * (total - t) + b * t) / max 1 total).toUInt8
  let horizon := (h * 62) / 100
  for y in [:h] do
    for x in [:w] do
      if y < horizon then
        let r := lerp (ch skyTop 0x1000000) (ch skyBot 0x1000000) y (max 1 horizon)
        let g := lerp (ch skyTop 0x10000) (ch skyBot 0x10000) y (max 1 horizon)
        let b := lerp (ch skyTop 0x100) (ch skyBot 0x100) y (max 1 horizon)
        -- Subtle sun disc in upper-right quadrant
        let dx : Int := (x : Int) - ((w * 72 / 100 : Nat) : Int)
        let dy : Int := (y : Int) - ((h * 28 / 100 : Nat) : Int)
        let d2 := dx * dx + dy * dy
        let rad : Int := (min w h / 9 : Nat)
        if d2 ≤ rad * rad then
          px := px.push 252 |>.push 244 |>.push 222 |>.push 255
        else
          px := px.push r |>.push g |>.push b |>.push 255
      else
        let ridge : Nat := horizon - min 14 (((x * 7) % 29 + (x * 3) % 13) / 3)
        let t := y - min y ridge
        let denom := max 1 (h - ridge)
        let r := lerp (ch ground 0x1000000) ((ch ground 0x1000000) * 65 / 100) t denom
        let g := lerp (ch ground 0x10000) ((ch ground 0x10000) * 65 / 100) t denom
        let b := lerp (ch ground 0x100) ((ch ground 0x100) * 65 / 100) t denom
        px := px.push r |>.push g |>.push b |>.push 255
  return { width := w, height := h, rgba := px, generation := 1 }

private def sampleSidebarRows : Array SidebarRow := #[
  { widgetId := 1001, id := "nav:library", kind := .nav, title := "All Photos", icon := "grid", badge := some 1284 },
  { widgetId := 1002, id := "nav:favorites", kind := .nav, title := "Favorites", icon := "heart", badge := some 96 },
  { widgetId := 1003, id := "nav:imports", kind := .nav, title := "Camera Imports", icon := "camera", isRunning := true, badgeText := "2/8" },
  { widgetId := 1010, id := "sec:collections", kind := .sectionHeader, title := "COLLECTIONS", hasPlusAction := true },
  { widgetId := 1011, id := "dir:kyoto", kind := .folder, title := "Kyoto Autumn", depth := 0, expanded := true, expandable := true, hasPlusAction := true, badge := some 42 },
  { widgetId := 1012, id := "item:arashiyama", kind := .item, title := "Arashiyama Dawn", icon := "photo", depth := 1, badge := some 18 },
  { widgetId := 1013, id := "item:fushimi", kind := .item, title := "Fushimi Inari RAW", icon := "film", depth := 1, badge := some 14 },
  { widgetId := 1014, id := "item:kamo", kind := .item, title := "Kamo River Dusk", icon := "photo", depth := 1, badge := some 10 },
  { widgetId := 1015, id := "dir:alps", kind := .folder, title := "Chamonix X-T5", depth := 0, expanded := false, expandable := true, badge := some 64 },
  { widgetId := 1020, id := "sec:notes", kind := .sectionHeader, title := "FIELD NOTES", hasPlusAction := true },
  { widgetId := 1021, id := "note:recipes", kind := .item, title := "Classic Neg. Exposure", icon := "note", depth := 0 },
  { widgetId := 1022, id := "note:voice", kind := .item, title := "Voice Memo — Shijo", icon := "waveform", depth := 0, shortcut := "02:14" },
  { widgetId := 1099, id := "footer:settings", kind := .footer, title := "B2 Sync · dgx-spark", icon := "settings", shortcut := "⌘," }
]

private def sampleMediaTiles : Array MediaTile := #[
  { id := "ph:1", title := "DSCF4812.RAF", badge := "RAF", aspectW := 3, aspectH := 2, favorite := true, placeholderColor := 0x34495EFF },
  { id := "ph:2", title := "DSCF4815.RAF", badge := "RAW+JPG", aspectW := 4, aspectH := 5, favorite := true, placeholderColor := 0x4A3B32FF },
  { id := "ph:3", title := "DSCF4819.JPG", badge := "Classic Neg.", aspectW := 3, aspectH := 2, favorite := false, placeholderColor := 0x2E4A3EFF },
  { id := "ph:4", title := "DSCF4821.RAF", badge := "RAF", aspectW := 16, aspectH := 10, favorite := false, placeholderColor := 0x3D354BFF },
  { id := "ph:5", title := "DSCF4824.RAF", badge := "Acros+R", aspectW := 4, aspectH := 3, favorite := true, placeholderColor := 0x3A3A3CFF },
  { id := "ph:6", title := "DSCF4829.JPG", badge := "Nostalgic Neg.", aspectW := 3, aspectH := 2, favorite := false, placeholderColor := 0x523E2EFF },
  { id := "ph:7", title := "DSCF4833.RAF", badge := "RAF", aspectW := 3, aspectH := 2, favorite := false, placeholderColor := 0x2B4450FF },
  { id := "ph:8", title := "DSCF4837.RAF", badge := "RAW+JPG", aspectW := 5, aspectH := 4, favorite := true, placeholderColor := 0x45382EFF },
  { id := "ph:9", title := "DSCF4840.JPG", badge := "Velvia", aspectW := 3, aspectH := 2, favorite := false, placeholderColor := 0x2F4838FF }
]

private def buildPhotoBank : TwoTierImageBank := Id.run do
  let mut bank := TwoTierImageBank.create 32 4
  let palettes : List (String × Color × Color × Color) := [
    ("ph:1", 0x2B4C7EFF, 0xD98A5FFF, 0x2C3539FF),
    ("ph:2", 0x3B3054FF, 0xC87D87FF, 0x26222EFF),
    ("ph:3", 0x264E46FF, 0x88B399FF, 0x1E2E2AFF),
    ("ph:4", 0x1F3A52FF, 0x6E98BAFF, 0x24303CFF),
    ("ph:5", 0x3C3C40FF, 0x9A9AA0FF, 0x222225FF),
    ("ph:6", 0x5C3A28FF, 0xE0A96DFF, 0x32221AFF),
    ("ph:7", 0x223E4AFF, 0x76A5AFFF, 0x1B2B32FF),
    ("ph:8", 0x4A3628FF, 0xC69C72FF, 0x2B2018FF),
    ("ph:9", 0x244232FF, 0x7BA68AFF, 0x192B22FF)
  ]
  for (k, c1, c2, c3) in palettes do
    let (b', _) := bank.putThumb k (mkSyntheticPhoto 240 180 c1 c2 c3)
    bank := b'
  return bank

private def buildOperationalStage (theme : LeanUI.Theme) (stageW stageH : Nat) : WidgetNode :=
  let tabs : List SegmentedTab := [
    { widgetId := 2001, id := "all", label := "All", count := some 42 },
    { widgetId := 2002, id := "fav", label := "Favorites", icon := "heart", count := some 12 },
    { widgetId := 2003, id := "raw", label := "RAW", icon := "film", count := some 28 }
  ]
  let topbar := buildStageTopbar theme stageW "Arashiyama Dawn" "3 selected · 24.8 MB"
    []
    [buildSegmentedTabs theme tabs "all"]
    [buildMetricBadge theme "USB-C · X-T5" "usb" (some theme.palette.success),
     buildActionPill theme { widgetId := 2010, label := "Export 3", icon := "download", variant := .primary }]
  WidgetNode.box
    (BoxStyle.col 0 |>.withFixedSize (pxToSub stageW) (pxToSub stageH))
    [topbar]

private def buildEditorialStage (theme : LeanUI.Theme) (stageW stageH : Nat) : WidgetNode :=
  let pal := theme.palette
  let topbar := buildStageTopbar theme stageW "Kyoto Light & Film Acoustics" "Updated 14:32 · Synced"
    []
    []
    [buildMetricBadge theme "02:14" "waveform" (some pal.accent),
     buildActionPill theme { widgetId := 3001, label := "Share", icon := "upload", variant := .subtle }]
    (useEditorialTitle := true)
  let bodyW := min (stageW - min stageW 96) 640
  let h1Style := serifText theme 26 34 pal.textStrong 600
  let pStyle := serifText theme 16 26 pal.textPrimary 400
  let metaStyle := tabularMonoText theme 12 18 pal.textMuted
  let voiceCard : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row (pxToSub 12)
        |>.withAlign .center
        |>.withPadding (Edges.xy (pxToSub 14) (pxToSub 10))
        |>.withFixedSize (pxToSub bodyW) (pxToSub 48))
      pal.surface (CornerRadii.uniform (pxToSub 9))
      (BorderStyle.uniform theme.borderWidth pal.borderSubtle)
      [icon "play" pal.accent 16,
       icon "waveform" pal.textSecondary 18,
       measuredLabel (pxToSub 18) [unshapedRun (uiText theme pal.textPrimary 500) "Shijo Bridge Morning Ambience"] 1,
       measuredLabel (pxToSub 18) [unshapedRun metaStyle "00:48 / 02:14"]]
  let articleCol : WidgetNode :=
    WidgetNode.box
      (BoxStyle.col (pxToSub 14)
        |>.withPadding (Edges.trbl (pxToSub 36) (pxToSub 48) (pxToSub 32) (pxToSub 48))
        |>.withFixedSize (pxToSub stageW) (pxToSub (stageH - min stageH 35)))
      [measuredLabel (pxToSub 18) [unshapedRun metaStyle "2026-12-08 · KYOTO · FUJIFILM X-T5 · XF 35MM F1.4"],
       measuredLabel (pxToSub 34) [unshapedRun h1Style "Morning Mist Along the Kamo River"],
       voiceCard,
       measuredLabel (pxToSub 26) [unshapedRun pStyle "Warm paper surfaces hold long-form prose without glare while the frosted operational sidebar recedes quietly into the window frame."],
       measuredLabel (pxToSub 26) [unshapedRun pStyle "Tabular Lilex timestamps and HarfBuzz-centered action pills keep telemetry crisp alongside Michelangelus editorial typography."]]
  WidgetNode.box
    (BoxStyle.col 0 |>.withFixedSize (pxToSub stageW) (pxToSub stageH))
    [topbar, articleCol]

private def sampleContextMenu : ContextMenuState :=
  let moveChildren : Array MenuItem := #[
    MenuItem.action "mv:kyoto" "Kyoto Autumn" "folder",
    MenuItem.action "mv:alps" "Chamonix X-T5" "folder",
    MenuItem.action "mv:tokyo" "Tokyo Night Walk" "folder"
  ]
  { x := 184
    y := 196
    hovered := some 2
    subOpen := some 2
    subHovered := some 0
    inSub := true
    items := #[
      MenuItem.action "act:open" "Open 3 Selected" "expand" "↵",
      MenuItem.action "act:fav" "Favorite Selected" "heart" "F",
      MenuItem.folderSubmenu "act:move" "Move to Collection" moveChildren "folder",
      MenuItem.action "act:rename" "Rename Inline…" "rename" "F2",
      MenuItem.action "act:export" "Export Originals…" "download" "⌘E",
      MenuItem.separator,
      MenuItem.action "act:trash" "Move 3 Items to Trash" "trash" "⌫" (danger := true)
    ] }

private def samplePaletteItems : Array PaletteItem := #[
  { id := "cmd:arashiyama", title := "Arashiyama Dawn", subtitle := "Kyoto Autumn · 18 RAW+JPEG photos", icon := "photo", shortcut := "↵" },
  { id := "cmd:import", title := "Import from Fujifilm X-T5", subtitle := "USB-C PTP · 28 new frames ready", icon := "camera", shortcut := "⌘I" },
  { id := "cmd:note", title := "New Voice & Markdown Note", subtitle := "Scribe · ~/Notes/Kyoto", icon := "microphone", shortcut := "⌘N" },
  { id := "cmd:theme", title := "Toggle Dark / Light Appearance", subtitle := "Syncs live with XDG Desktop Portal", icon := "sun", shortcut := "⌘⇧L" },
  { id := "cmd:sync", title := "Verify Backblaze B2 Archive", subtitle := "dgx-spark hub · 0 pending uploads", icon := "cloud", shortcut := "⌘⇧S" }
]

/-- Render all 8 Dark & Light `LeanUI.Kit` golden PNGs into `outDir`. -/
def renderAllKitGoldens (outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  let fonts ← KitFontBank.openDefault
  try
    let (winW, winH, sc) := (1280, 800, 120)
    let layout : ShellLayoutState := { sidebarVisible := true, sidebarWidthPx := 220 }
    let sbW := layout.effectiveSidebarWidthPx
    let stageW := winW - sbW
    let bank := buildPhotoBank
    let imgStore := bank.toImageStore
    let masonryCfg : MasonryConfig := { targetColWidthPx := 225, gapPx := 12, padPx := 16, cornerRadiusPx := 6 }
    let (computedTiles, _, _) := layoutMasonry masonryCfg stageW sampleMediaTiles

    -- Multi-selection: 2 sidebar items selected via Shift-click, 3 photos selected in masonry grid
    let sbOrder := (sampleSidebarRows.map (·.id)).toList
    let sbSel := (({} : SelectionState String).plainClick "item:arashiyama").shiftClick sbOrder "item:fushimi"
    let gridOrder := (sampleMediaTiles.map (·.id)).toList
    let gridSel := ((({} : SelectionState String).plainClick "ph:1").shiftClick gridOrder "ph:2").toggleClick "ph:5"

    let topbarCfg : SidebarTopbarConfig := {
      showToggle := true, showBackForward := true, canBack := true, canForward := false,
      showSearch := true, showNew := true, newIcon := "plus"
    }

    for mode in [ThemeMode.dark, ThemeMode.light] do
      let suffix := if mode.isDark then "dark" else "light"
      let opTheme := resolveTheme .operational mode (frosted := true)
      let edTheme := resolveTheme .editorial mode (frosted := true)

      let masonryPrims := emitMasonryGridPrims sc opTheme masonryCfg
        (sbW : Int) 35 stageW (winH - 35) 0 sampleMediaTiles computedTiles gridSel (some "ph:3") bank.thumbs

      let baseSpec : AppShellFrameSpec := {
        theme := opTheme
        layout := layout
        topbar := topbarCfg
        sidebarRows := sampleSidebarRows
        sidebarSelection := sbSel
        hoveredHitId := some 1011
        spinnerPhase := 14
        stageWidget := some (buildOperationalStage opTheme stageW winH)
        stageCustomPrims := masonryPrims
      }

      -- 1. Operational Shell + Multi-Select Sidebar + Toolbar + Masonry Grid
      renderShellGoldenToPng fonts winW winH sc baseSpec
        (outDir / s!"kit_operational_shell_{suffix}.png") imgStore

      -- 2. Cascading Multi-Level Context Menu + Native Inline Rename (Dark & Light!)
      let renameState := InlineRenameState.start "item:kamo" "Kamo River Dusk"
      let menuSpec : AppShellFrameSpec := {
        baseSpec with
        inlineRename := some { renameState with selectAll := false, cursor := 10, preedit := "´" }
        contextMenu := some sampleContextMenu
      }
      renderShellGoldenToPng fonts winW winH sc menuSpec
        (outDir / s!"kit_context_menu_{suffix}.png") imgStore

      -- 3. 560px Command Palette with IME Preedit (Dark & Light!)
      let palState : PaletteState := {
        isOpen := true
        query := "Kyoto "
        preedit := "é"
        selectedIdx := 0
      }
      let palSpec : AppShellFrameSpec := {
        baseSpec with
        palette := palState
        paletteItems := samplePaletteItems
      }
      renderShellGoldenToPng fonts winW winH sc palSpec
        (outDir / s!"kit_command_palette_{suffix}.png") imgStore

      -- 4. Editorial Shell (Warm Charcoal #131110 & Warm Paper #FBFAF6 + Michelangelus + Frosted Sidebar)
      let edSpec : AppShellFrameSpec := {
        theme := edTheme
        layout := layout
        topbar := { topbarCfg with newIcon := "new-note" }
        sidebarRows := sampleSidebarRows
        sidebarSelection := ({} : SelectionState String).plainClick "note:voice"
        spinnerPhase := 14
        stageWidget := some (buildEditorialStage edTheme stageW winH)
      }
      renderShellGoldenToPng fonts winW winH sc edSpec
        (outDir / s!"kit_editorial_shell_{suffix}.png")
  finally
    fonts.close

/-- Interactive live Wayland window state for `leanui-kit-goldens --live`. -/
structure LiveKitState where
  mode : ThemeMode := .dark
  layout : ShellLayoutState := { sidebarVisible := true, sidebarWidthPx := 220 }
  sidebarRows : Array SidebarRow := sampleSidebarRows
  sidebarSelection : SelectionState String :=
    (({} : SelectionState String).plainClick "item:arashiyama").shiftClick
      (sampleSidebarRows.map (·.id)).toList "item:fushimi"
  palette : PaletteState := {}
  inlineRename : Option InlineRenameState := none

private def liveKitFocusTraps (st : LiveKitState) : List (List EntityId) :=
  if st.palette.isOpen then
    let filtered := st.palette.filterItems samplePaletteItems
    let rowIds := (List.range filtered.size).map fun i => paletteRowHitBase + i
    [[paletteCardHitId] ++ rowIds]
  else if st.inlineRename.isSome then
    [[inlineRenameHitId]]
  else
    []

private def stepLiveKitEvent (rt : Runtime.RuntimeState LiveKitState) (st : LiveKitState)
    (ev : Event) : LiveKitState × Damage :=
  let fullDmg : Damage := some rt.viewportDeviceRect
  if st.palette.isOpen then
    let filtered := st.palette.filterItems samplePaletteItems
    match ev with
    | .text utf8 =>
      let next := st.palette.insertText utf8
      if next == st.palette then (st, none) else ({ st with palette := next }, fullDmg)
    | .preedit utf8 cb ce =>
      let next := st.palette.setPreeditWithCaret utf8 cb ce
      if next == st.palette then (st, none) else ({ st with palette := next }, fullDmg)
    | .imeBatch delBefore delAfter commit preedit _ _ =>
      let next := st.palette.applyImeBatch delBefore delAfter commit preedit
      if next == st.palette then (st, none) else ({ st with palette := next }, fullDmg)
    | .scroll _ _ _ dy =>
      let next := st.palette.onScroll filtered.size dy
      if next == st.palette then (st, none) else ({ st with palette := next }, fullDmg)
    | .pointerButton xSub ySub btn true =>
      if btn == 1 || btn == 272 then
        match rt.hitRegions.find? (fun p => p.1 == paletteCardHitId) with
        | some (_, cardR) =>
          let inCard :=
            cardR.x ≤ xSub && xSub < cardR.x + cardR.w &&
            cardR.y ≤ ySub && ySub < cardR.y + cardR.h
          if !inCard then
            ({ st with palette := st.palette.close }, fullDmg)
          else if ySub - cardR.y < Int.ofNat (pxToSub 46) then
            let innerWSub : SubPx :=
              if cardR.w.toNat > pxToSub 16 then cardR.w.toNat - pxToSub 16 else cardR.w.toNat
            let queryWSub : SubPx :=
              if innerWSub > pxToSub 92 then innerWSub - pxToSub 92 else pxToSub 40
            let queryRelXPx : Int :=
              (xSub - cardR.x) / Int.ofNat subPerPx - Int.ofNat paletteQueryOriginInCardPx
            let next := st.palette.clickAtPx queryRelXPx queryWSub
            if next == st.palette then (st, none) else ({ st with palette := next }, fullDmg)
          else (st, none)
        | none => (st, none)
      else (st, none)
    | .activate hitId =>
      if hitId ≥ paletteRowHitBase && hitId < paletteRowHitBase + filtered.size then
        ({ st with palette := { st.palette.close with selectedIdx := hitId - paletteRowHitBase } }, fullDmg)
      else (st, none)
    | .key sym mods kst =>
      if kst == .pressed || kst == .repeated then
        let sc := max 1 rt.wayland.scale120
        let logH := max 1 ((rt.wayland.deviceBufferSize.2 * 120) / sc)
        let pageRows := paletteMaxVisibleRows logH
        let (pal', _, consumed) := st.palette.onKey filtered sym mods (kst == .repeated) pageRows
        if consumed && pal' != st.palette then ({ st with palette := pal' }, fullDmg) else (st, none)
      else (st, none)
    | _ => (st, none)
  else if let some ir := st.inlineRename then
    match ev with
    | .text utf8 =>
      let next := ir.insertText utf8
      if next == ir then (st, none) else ({ st with inlineRename := some next }, fullDmg)
    | .preedit utf8 cb ce =>
      let next := ir.setPreeditWithCaret utf8 cb ce
      if next == ir then (st, none) else ({ st with inlineRename := some next }, fullDmg)
    | .imeBatch delBefore delAfter commit preedit _ _ =>
      let next := ir.applyImeBatch delBefore delAfter commit preedit
      if next == ir then (st, none) else ({ st with inlineRename := some next }, fullDmg)
    | .pointerButton xSub ySub btn true =>
      if btn == 1 || btn == 272 then
        match rt.hitRegions.find? (fun p => p.1 == inlineRenameHitId) with
        | some (_, renR) =>
          let inRen :=
            renR.x ≤ xSub && xSub < renR.x + renR.w &&
            renR.y ≤ ySub && ySub < renR.y + renR.h
          if inRen then
            let innerWSub := InlineRenameState.renameFieldInnerWSub renR.w.toNat
            let relXPx : Int := (xSub - renR.x) / Int.ofNat subPerPx
            let next := ir.clickAtPx relXPx 7 innerWSub
            if next == ir then (st, none) else ({ st with inlineRename := some next }, fullDmg)
          else (st, none)
        | none => (st, none)
      else (st, none)
    | .key sym mods kst =>
      if kst == .pressed || kst == .repeated then
        match ir.onKey sym mods with
        | .editing next =>
          if next == ir then (st, none) else ({ st with inlineRename := some next }, fullDmg)
        | .commit rowId newTitle =>
          let rows' := st.sidebarRows.map fun r => if r.id == rowId then { r with title := newTitle } else r
          ({ st with sidebarRows := rows', inlineRename := none }, fullDmg)
        | .cancel =>
          ({ st with inlineRename := none }, fullDmg)
      else (st, none)
    | _ => (st, none)
  else
    match ev with
    | .key sym mods kst =>
      if kst == .pressed || kst == .repeated then
        let (pal', _, consumed) := st.palette.onKey samplePaletteItems sym mods (kst == .repeated)
        if consumed then ({ st with palette := pal' }, fullDmg)
        else if sym == 0xffbf && kst == .pressed then
          ({ st with inlineRename := some (InlineRenameState.start "item:arashiyama" "Arashiyama Dawn") }, fullDmg)
        else (st, none)
      else (st, none)
    | .activate id =>
      if id == topbarSearchHitId then ({ st with palette := st.palette.openFresh }, fullDmg)
      else (st, none)
    | _ => (st, none)

/-- Open a live Wayland `xdg_toplevel` window (`app_id = "org.leanui.kitdemo"`) exercising
`AppShell`, `CommandPalette` (`Ctrl+K`), `InlineRenameState` (`F2`), and `VirtualMasonryGrid`. -/
def runLiveKitWindow (isDark : Bool := true) (width : Nat := 1280) (height : Nat := 800) : IO UInt32 := do
  let fonts ← KitFontBank.openDefault
  let bank := buildPhotoBank
  let imgStore := bank.toImageStore
  let gridOrder := (sampleMediaTiles.map (·.id)).toList
  let gridSel := ((({} : SelectionState String).plainClick "ph:1").shiftClick gridOrder "ph:2").toggleClick "ph:5"
  let masonryCfg : MasonryConfig := { targetColWidthPx := 225, gapPx := 12, padPx := 16, cornerRadiusPx := 6 }
  let topbarCfg : SidebarTopbarConfig := {
    showToggle := true, showBackForward := true, canBack := true, canForward := false,
    showSearch := true, showNew := true, newIcon := "plus"
  }
  let initSt : LiveKitState := { mode := if isDark then .dark else .light }
  let cfg : Runtime.RuntimeConfig := {
    title := "LeanUI Kit Demo"
    width := width
    height := height
    darkTheme := isDark
    headless := false
  }
  let rt0 ← Runtime.openWindowRuntime cfg "org.leanui.kitdemo" initSt
  try
    let viewFn (rt : Runtime.RuntimeState LiveKitState) : IO (Runtime.FrameView × List Runtime.ScrollRegion) := do
      let st := rt.app
      let sc := max 1 rt.wayland.scale120
      let (devW, devH) := rt.wayland.deviceBufferSize
      let logW := max 1 ((devW * 120) / sc)
      let logH := max 1 ((devH * 120) / sc)
      let sbW := st.layout.effectiveSidebarWidthPx
      let stageW := max 1 (logW - min logW sbW)
      let opTheme := resolveTheme .operational st.mode (frosted := true)
      let (computedTiles, _, _) := layoutMasonry masonryCfg stageW sampleMediaTiles
      let masonryPrims := emitMasonryGridPrims sc opTheme masonryCfg
        (sbW : Int) 35 stageW (logH - min logH 35) 0 sampleMediaTiles computedTiles gridSel (some "ph:3") bank.thumbs
      let filtered := st.palette.filterItems samplePaletteItems
      let spec : AppShellFrameSpec := {
        theme := opTheme
        layout := st.layout
        topbar := topbarCfg
        sidebarRows := st.sidebarRows
        sidebarSelection := st.sidebarSelection
        inlineRename := st.inlineRename
        hoveredHitId := rt.hoveredEntity
        stageWidget := some (buildOperationalStage opTheme stageW logH)
        stageCustomPrims := masonryPrims
        palette := st.palette
        paletteItems := filtered
        focus := rt.focus
      }
      let fv ← composeAppShellScene (toTreeShaper fonts) rt.atlas devW devH sc spec rt.frameStats
      return (fv, [])
    let focusChg (prev next : LiveKitState) (_ : Event) : Option Nat :=
      if !prev.palette.isOpen && next.palette.isOpen then some paletteCardHitId
      else if prev.inlineRename.isNone && next.inlineRename.isSome then some inlineRenameHitId
      else none
    let clearPre (st : LiveKitState) : LiveKitState × Bool :=
      if !st.palette.preedit.isEmpty then ({ st with palette := { st.palette with preedit := "" } }, true)
      else match st.inlineRename with
        | some ir =>
          if !ir.preedit.isEmpty then ({ st with inlineRename := some { ir with preedit := "" } }, true)
          else (st, false)
        | none => (st, false)
    let rtEnd ← Runtime.runWindow rt0 stepLiveKitEvent viewFn
      (focusChange := focusChg)
      (focusTraps := liveKitFocusTraps)
      (clearPreedit := clearPre)
      (images := fun _ => imgStore)
    Runtime.shutdownRuntime rtEnd
    return 0
  finally
    fonts.close

end LeanUI.Kit.GoldenDemo

def main (args : List String) : IO UInt32 := do
  if args.contains "--live" then
    let isDark := !(args.contains "--light")
    return (← LeanUI.Kit.GoldenDemo.runLiveKitWindow isDark)
  let outDir : System.FilePath :=
    match args with
    | "--headless-golden" :: dir :: _ => dir
    | dir :: _ => dir
    | [] => "kit-goldens"
  LeanUI.Kit.GoldenDemo.renderAllKitGoldens outDir
  IO.println s!"leanui-kit-goldens: rendered 8 Dark/Light PNGs into {outDir}"
  return 0
