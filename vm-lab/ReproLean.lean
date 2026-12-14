import LeanUI.Kit.Shaper
import LeanUI.WebView.Session
import LeanUI.Widgets.Composer
import LeanUI.Widgets.FenwickHeightIndex

open LeanUI LeanUI.Kit LeanUI.Kit.AppShell LeanUI.Kit.ContextMenu
open LeanUI.Kit.Shaper LeanUI.Widgets

def probeTheme : Theme := LeanUI.Kit.Theme.resolveTheme .operational .dark
def probeScale : Nat := 192

def checkProbe {α : Type} [BEq α] [Repr α] (name : String) (observed expected : α) : IO Bool := do
  let ok := observed == expected
  let singleLine := fun (value : α) => (reprStr value).replace "\n" " "
  IO.println s!"{if ok then "PASS" else "RED"} {name} observed={singleLine observed} expected={singleLine expected}"
  return ok

def caretProbe (fonts : KitFontBank) (label text : String) (position glyphIndex : Nat)
    (ligatures : Bool := false) : IO Bool := do
  let composer : ComposerBuffer := { text, cursorOffset := position }
  let runs := buildComposerInlineRuns probeTheme composer
  let runs := if ligatures then
    runs.map (fun run => { run with style := { run.style with ligatures := true, monospace := true, tabularNums := true } })
    else runs
  let indexed := buildComposerEditorRuns runs
  let caret : TextCaretSpec := { owner := composer.composerWidgetId, pos := composer.cursorOffset,
                                 length := text.length, color := probeTheme.palette.textPrimary }
  let node := WidgetNode.text (BoxStyle.col 0) (pxToSub 24) indexed none (some caret)
  let focus : FocusState := { owner := some caret.owner }
  let atlas : Text.GlyphAtlasCache := { pageWidth := 512, pageHeight := 512, pad := 1 }
  if ligatures then
    let style := runs.head!.style
    let face := fonts.faceFor style
    let glyphIds := fun (shaped : List InlineRun) => shaped.flatMap (fun run => run.glyphs.map (·.glyphId))
    let (_, plain) ← shapeKitTextRun atlas face probeScale style "-calt,-liga" "->"
    let (_, enabled) ← shapeKitTextRun atlas face probeScale style "calt,liga" "->"
    if glyphIds plain == glyphIds enabled then
      throw (IO.userError "installed mono face does not shape the -> ligature")
    IO.println s!"CONTROL {label} arrow={repr (glyphIds plain)}→{repr (glyphIds enabled)}"
  let (_, shaped) ← shapeKitWidgetTree fonts atlas probeScale node
  let (box, _) := renderWidgetTree probeScale (pxToSub 500) (pxToSub 100) focus probeTheme shaped
  let some line := box.lines.head? | throw (IO.userError "composer line missing")
  let some glyph := line.glyphs[glyphIndex]? | throw (IO.userError "expected shaped insertion stop missing")
  let expected := roundDev probeScale (box.contentRectSub.x + glyph.relX)
  let [Prim.quad observed _ _ _ _] := emitTextCaret probeScale focus box (pxToSub 24) (some caret)
    | throw (IO.userError "composer caret primitive missing")
  let endOfLine := roundDev probeScale (box.contentRectSub.x + line.widthSub)
  if expected >= endOfLine || line.glyphs.any (fun placed => placed.glyph.atlasSrc.w > 0) == false then
    throw (IO.userError "invalid native shaping control")
  let leftIndex := if ligatures then 3 else 6
  let rightIndex := if ligatures then 7 else 9
  let some left := line.glyphs[leftIndex]? | throw (IO.userError "left insertion stop missing")
  let some right := line.glyphs[rightIndex]? | throw (IO.userError "right insertion stop missing")
  let rows := editorRows box.lines text.length
  let y := line.ySub + line.heightSub / 2
  let clicked := ({ text } : ComposerBuffer).clickAt rows glyph.relX y
  let draggedLeft := clicked.dragTo rows left.relX y
  let draggedRight := draggedLeft.dragTo rows right.relX y
  IO.println s!"CONTROL {label} end={endOfLine} clusters={repr (line.glyphs.map (·.glyph.cluster))}"
  checkProbe label (observed.x, clicked.cursorOffset, draggedLeft.selectedText, draggedRight.selectedText)
    (expected, position, if ligatures then "é " else "w", if ligatures then "->" else "or")

def fenwickProbe : IO Bool := do
  let tree := FenwickHeightTree.ofHeights #[64, 0, 130, 23]
  let updated := (tree.setHeight 2 17).pushHeight 127
  let offsets := [0, 63, 64, 193, 194, 217, 300].map tree.locate
  let updatedOffsets := [64, 80, 81, 103, 104, 230, 231, 300].map updated.locate
  checkProbe "fenwick-variable-height" (offsets, updatedOffsets, updated.totalHeight)
    ([(0, 0), (0, 63), (2, 0), (2, 129), (3, 0), (3, 23), (3, 23)],
     [(2, 0), (2, 16), (3, 0), (3, 22), (4, 0), (4, 126), (4, 127), (4, 127)], 231)

def maskProbe (spec : AppShellFrameSpec) (target : EntityId) (label : String) : IO Bool := do
  let shaper : TreeShaper Unit := fun atlas _ node => pure (atlas, node)
  let (_, _, _, hits, _) ← composeAppShellScene shaper () 2560 1600 probeScale spec
  let some (_, region) := hits.find? (fun pair => pair.1 == target)
    | throw (IO.userError s!"control region {target} missing")
  let anchorX := (region.x + region.w / 2) / subPerPx
  let anchorY := (region.y + region.h / 2) / subPerPx
  let testX := anchorX * subPerPx
  let testY := (anchorY + 1) * subPerPx
  if hitTest hits testX testY != some target then
    throw (IO.userError s!"control point for {label} does not hit {target}")
  let menu : ContextMenuState := { x := anchorX - 2, y := anchorY, items := #[MenuItem.action "one" "One"] }
  let panel := primaryRect menu 1600 1000
  if !panel.contains anchorX (anchorY + 1) || (hitPrimaryAt menu 1600 1000 anchorX (anchorY + 1)).isSome then
    throw (IO.userError "control point is not inside non-row menu padding")
  let (_, _, _, masked, _) ← composeAppShellScene shaper () 2560 1600 probeScale { spec with contextMenu := some menu }
  let observed := hitTest masked testX testY
  IO.println s!"CONTROL {label} unmasked={target} actual={repr observed} point={anchorX},{anchorY + 1}"
  checkProbe label (observed == some target) false

def runRepros : IO UInt32 := do
  let fonts ← KitFontBank.openDefault
  let caretChecks ← try
      let word ← caretProbe fonts "L5-word-2" "hello world" 7 7
      let accent ← caretProbe fonts "L5-accent-ligature" "café -> ok" 5 5 true
      pure (word && accent)
    finally fonts.close
  let layout : ShellLayoutState := { sidebarWidthPx := 221 }
  let stage : EntityId := 90101
  let spec : AppShellFrameSpec := {
    theme := probeTheme
    layout := layout
    stageCustomHitsSub := [(stage, ⟨pxToSub 300, pxToSub 80, pxToSub 80, pxToSub 40⟩)]
  }
  let maskStage ← maskProbe spec stage "L8-mask-stage"
  let maskSidebar ← maskProbe spec LeanUI.Kit.SidebarTree.topbarToggleHitId "L8-mask-sidebar"
  let round ← checkProbe "L8-sidebar-width"
    (layout.effectiveSidebarWidthDev probeScale,
      LeanUI.WebView.HybridInputSession.splitDevX 2560 probeScale true 221,
      LeanUI.WebView.HybridInputSession.roundSubToDev probeScale (pxToSub 221))
    (354, 354, 354)
  let fenwick ← fenwickProbe
  return if caretChecks && maskStage && maskSidebar && round && fenwick then 0 else 1

def liveProbe (args : List String) : IO UInt32 := do
  let config := { Runtime.parseRuntimeArgs args with title := "LeanUI Wave 0", gpuMode := .disabled }
  let runtime ← Runtime.openWindowRuntime config "leanui-wave0" ((0, 0) : Int × Int)
  let finished ← Runtime.runWindow runtime (fun state previous event =>
    match event with
    | .pointerMove x _ => ((x, previous.2), some state.viewportDeviceRect)
    | .scroll _ _ _ dy => ((previous.1, previous.2 + dy), some state.viewportDeviceRect)
    | _ => (previous, none)) (fun state => do
      let out ← IO.getStdout
      out.putStrLn s!"frame pointer_x_sub={state.app.1} scroll_y_sub={state.app.2} backend={repr state.vulkan.backend}"
      out.flush
      let color : Color := if state.app.1 < pxToSub 700 then 0x184064FF
        else if state.app.2 == 24 then 0xA04064FF else 0x684064FF
      let scene : Scene := #[.quad state.viewportDeviceRect color 0 0 0,
        .quad ⟨40, 40, 160, 160⟩ 0x42C980FF 0 0 0]
      pure ((state.atlas, 0x000000FF, scene, [], []), []))
  Runtime.shutdownRuntime finished
  return 0

def main (args : List String) : IO UInt32 :=
  match args with
  | "--live" :: rest => liveProbe rest
  | _ => runRepros
