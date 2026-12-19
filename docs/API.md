# lean-ui API map

Where things are and which function to reach for. Module paths are under `lean/LeanUI/`; everything is
in the `LeanUI` namespace unless noted. Read a module's doc comment first; names below were checked
against the source at the time of writing, so `grep` for one if it moved.

Units: lengths are `SubPx` (`Nat`, 1/64 of a logical pixel): write `pxToSub 12` for 12 px. Colours are
`Color` (`0xRRGGBBAA`). Scale is `scale120` (120 = 1.0x, 180 = 1.5x, 240 = 2.0x). Device pixels are
`Int`.

## The pipeline

```text
state ──view──▶ WidgetNode ──shape──▶ WidgetNode ──renderWidgetTree──▶ ComputedBox + SceneOutput ──▶ pixels
              (you)        Kit.Shaper     (glyphs)   Layout.lean + Scene.lean   (prims, hits, focus order)
```

| Step | Function | Where |
| :--- | :--- | :--- |
| Describe the screen | `WidgetNode.box/rrect/text/icon/image/scrollClip/...`, `WidgetNode.focusable` | `Scene.lean` |
| Shape text, rasterise icons | `Kit.Shaper.toTreeShaper fonts` (or `shapeKitWidgetTree`), fonts from `KitFontBank.openDefault` | `Kit/Shaper.lean` |
| Lay out and lower | `renderWidgetTree scale120 availW availH focus theme root : ComputedBox × SceneOutput` | `Scene.lean` |
| Rasterise on the CPU | `Vulkan.rasterizeScene w h clear atlas scene images` | `Vulkan.lean` |
| Rasterise with Vulkan, offscreen | `Vk.createOffscreenReadback`, `Vk.renderOffscreenInstanced` | `VulkanPipeline.lean` |
| Write a PNG | `Vulkan.writeFramebufferPNG` | `Vulkan.lean` |
| All of the above for a PNG | `Headless.layoutFrame`, `Headless.writePng` | `Headless.lean` |
| Show it in a window | `Runtime.initRuntime`, `Runtime.runWindow` | `Runtime.lean` |

## Core types (`Defs.lean`)

`Rect {x y w h : Int}`, `Color`, `EntityId := Nat` (widget id), `Event` (pointer, scroll, key, text,
IME preedit/batch, resize, scale, focus, `activate id`, drop, ...), `FocusState {owner traps}`,
`Damage` (`Option Rect`), `Prim` and `Scene := Array Prim` (the draw list), `RasterImage`, `ImageStore`,
`InlineRun`, `ShapedGlyph`.

## Building a tree

- **Boxes.** `BoxStyle` (`Style.lean`): `BoxStyle.row gap`, `BoxStyle.col gap`, then `.withPadding
  (Edges.xy x y)`, `.withAlign .center/.stretch/.start/.end_`, `.withJustify .center/.spaceBetween`,
  `.withFixedSize w h`, `.withFlex basis grow shrink`, `.withBg color`, `.withRadius r`,
  `.withBorder w color`, `.withShadow`; or a struct update (`{ BoxStyle.row 8 with grow := 1 }`).
  Flexbox: `align` is the cross axis, `justify` the main axis, `grow`/`basis`/`shrink` as in CSS.
- **Painted nodes.** `WidgetNode.rrect style fill radii border children (id)`, `.shadow`,
  `.linearGradient`, `.image style tex src`, `.icon`, `.scrollClip style scrollSpec child`,
  `.roundedClip`, `.opacityLayer`. `WidgetNode.mk` is the raw constructor (id, focusable,
  hit-testable, style, payload, children).
- **Text.** `Kit.Theme.measuredLabel lineHeightSub [unshapedRun style "text"]` after shaping becomes a
  correctly sized label. Styles: `Kit.Theme.uiText`, `captionText`, `serifText`, `tabularMonoText`, or
  `Theme.bodyText/headingText/codeText`. Do not measure text yourself; the shaper replaces
  `unshapedRun` glyphs with real advances before layout.
- **Icons.** `Kit.Icons.icon "check" color 14` (name, colour, size px). Names are listed in
  `Kit/Icons.lean` (`iconPaths`).
- **Interaction.** `WidgetNode.focusable id node` makes a node tab-reachable and hit-testable; pass
  `(some id)` to `rrect`/`box` to give it an id without focus.
- **Themes.** `Theme.obsidianDark`, `Theme.alabasterLight`, `Theme.warmPaperEditorial`,
  `Theme.warmCharcoalEditorial`, or `Kit.Theme.resolveTheme preset mode`. `theme.palette` has the
  semantic colours (`canvas`, `surface`, `border`, `textPrimary`, `accent`, `danger`, ...).

## Layout, scene, hit-testing

`renderWidgetTree` returns a `ComputedBox` tree (`Layout.lean`: `rectSub`, `rectDev`, `contentRect*`,
wrapped `lines`, scroll offsets) and a `SceneOutput`:

| Field | Meaning |
| :--- | :--- |
| `prims : Scene` | z-ordered draw list |
| `hitRegionsSub / hitRegionsDev` | `(EntityId × Rect)` for every hit-testable widget, logical sub-px / device px |
| `focusableOrder` | tab order |
| `boundsDamage`, `nodeRecords` | damage of the whole tree and per-node records for diffing frames |

`SceneOutput.hitTest s x y` and `hitTestDev` resolve a point to the topmost widget (`Kernel.hitTest`).
`diffWidgetTreesToDamage` / `sceneDiffDamage` turn two trees into dirty rectangles.
`Headless.layoutJson` and `Headless.treeJson` print all of this as JSON.

## Input and focus

Events are plain values. A reducer is `σ → Event → σ` (headless) or `σ → Event → σ × Damage` (the
live runtime). `Runtime.stepEvent` feeds an event through hover, press, scrollbar-drag and focus
handling before your reducer sees it; a click on a hit-testable widget becomes `Event.activate id`.
Focus: `FocusState.request/blur/pushTrap/popTrap/admits` (`Kernel.lean`), `cycleFocus` for Tab.
Text input arrives as `Event.text`, `Event.preedit`, `Event.imeBatch`; the multi-line editor model is
`Widgets/Composer.lean` (`ComposerBuffer`, undo/redo, attachments).

## Rendering a window

`Runtime.RuntimeConfig` (size, scale, theme, headless, GPU mode; `parseRuntimeArgs` reads CLI flags),
`Runtime.initRuntime cfg initialApp` (connects to the compositor or goes headless),
`Runtime.stepFrame` (one frame), `Runtime.runWindow` (the event loop). The `view` callback returns a
`FrameView := (atlas, clearColor, scene, hitRegions, focusOrder)`. `LeanUIDemo/Main.lean` is the full
worked example; `Runtime.runMain` is the minimal one.

### Live frame timings

Set `LEANUI_STATS=/path/to/frames.log` before starting a `Runtime.runWindow` app.
`1` selects `$XDG_RUNTIME_DIR/leanui-stats.log` (fallback directory `/tmp`).
Unset, empty, `0` or an open failure disables logging. With logging off, the probes skip
clock reads, accumulation, CPU sampling and log I/O. Existing runtime and Vulkan counters
still run. Logging flushes every row and can affect the next frame.

For example, run `LEANUI_STATS=1 lean/.lake/build/bin/leanui-kit-goldens --live`
on Wayland. The file starts with this whitespace-separated header.

```text
t_ms poll_us render_us since_prev_us damage_px pump_us view_us shape_us layout_us scene_us vk_record_us vk_present_us cpu_pct t_ns
```

Each row describes one successful presentation. Idle, deferred and aborted frames produce
no rows. Durations truncate to whole microseconds, so short work can measure zero. `NA`
means unavailable. `FrameStats.parseRow` returns the five base values and an optional
extension in header order. For an old five-field log the entire extension is `none`.
Old CPU timestamps preceded presentation and old damage was sampled before the event pump.

- `t_ns` is monotonic time at return from the Vulkan queue-present wrapper or Wayland
  shared-memory commit and flush. Compositor display and GPU completion can happen later.
  `t_ms` is the same timestamp in milliseconds. `since_prev_us` includes waits between
  presentations and is zero for the first row.
- `poll_us` covers the app poll callback. `pump_us` covers Wayland dispatch, coalescing,
  event reduction and redraw checks on the presenting iteration. Both precede `render_us`.
  `damage_px` is the requested bounding rectangle area after events, before backend expansion.
- `render_us` includes the whole `view_us` callback, interaction geometry updates and
  rendering, including Vulkan acquisition, recording, submission and presentation when
  applicable. On CPU shared memory the separate Wayland present is outside this timer.
- Pass `rt.frameStats` as the final argument to `Kit.AppShell.composeAppShellScene` or
  `renderPlacedWidget` as in the live Kit demo. Within `view_us`, the three widget columns
  sum the tree shaper, layout including tree conversion, and scene lowering respectively
  across placements. Other view work such as constructing widgets stays in the parent.
  Custom views without these probes report `NA` for those columns.
- `vk_record_us` covers the main command buffer from reset through end, including instanced
  scene preparation. The CPU-upload backend excludes earlier staging strips.
  `vk_present_us` covers present-info preparation and the queue call, excluding submission.
  Both are host times nested in render and unavailable on shared memory. Avoid adding
  nested columns to their parents.
- `cpu_pct` is the integer change in Linux process CPU time across all threads divided by
  elapsed presentation time, expressed as a percentage of one core. It can exceed 100.
  Sampling occurs just after each present. The first row and unavailable intervals use `NA`.

## Headless, tests and demos (`Headless.lean`)

`Headless.Options`, `layoutFrame`, `writePng`, `hitAt`, `treeJson`, `layoutJson`, `frameJson` (the
`--dump-layout` document: `{layout, hitRegions, focusOrder}`), and the app contract `App σ {init update view}` with `Step`
(`click id`, `clickAt x y`, `text s`), `App.replay`, `Demo` and `Demo.ofApp`. The command line parsing
shared by `lean-ui-render` and the examples is `parseCli`; `renderDemo` and `runExample` run a `Demo`.

## Widget catalogue

Namespaces: every module under `Widgets/` is in `LeanUI.Widgets` (for example
`LeanUI.Widgets.buildFieldWidget`); the Kit modules are `LeanUI.Kit.<Module>` (for example
`LeanUI.Kit.Toolbar.buildActionPill`, `LeanUI.Kit.Icons.icon`), except `Kit/Selection.lean`, which
is in `LeanUI.Kit`. `open` the namespace you need.

What is and is not here: there is no checkbox or toggle widget, so an app draws one itself from
`WidgetNode.box` and `rrect` (the todo example's checkmarks are an example). The field in
`Overlays.lean` (`FieldSpec`) only *displays* a label, a value and an error: it does not hold a
caret or route text input. Keep the text in your app state, apply `Event`s to it in `update`, and
pass it back as `value`. The multi-line editor (`Composer`) is the only widget with a text buffer.

| Widget | Module | Entry point |
| :--- | :--- | :--- |
| Variable-height virtual list | `Widgets/VirtualList.lean`, `FenwickHeightIndex.lean` | `buildVirtualListWidget` |
| Markdown, math, code in rich text | `Widgets/RichText.lean` | `buildRichDocumentWidget`, `buildMathWidget` |
| Virtualised source view | `Widgets/CodeBlock.lean` | `buildVirtualCodeBlock` |
| Unified and split diff | `Widgets/DiffViewer.lean` | `buildDiffViewerWidget` |
| Diagrams | `Widgets/MermaidSvg.lean` | `buildMermaidDiagramWidget` |
| Dialog, field, select, tooltip, toast, search | `Widgets/Overlays.lean` | `DialogSpec`, `FieldSpec`, `SelectSpec`, `SearchDialogSpec` |
| Multi-line editor | `Widgets/Composer.lean` | `buildComposerWidget` |
| Expandable tree | `Widgets/SidebarTree.lean` | `buildSidebarTreeWidget` |
| App shell, scene composer | `Kit/AppShell.lean` | `AppShellFrameSpec`, `composeAppShellScene` |
| Sidebar with rails, spinners, rename | `Kit/SidebarTree.lean` | `buildKitSidebar` |
| Toolbar, buttons, tabs, badges | `Kit/Toolbar.lean` | `buildActionPill`, `buildSegmentedTabs`, `buildMetricBadge`, `buildStageTopbar` |
| Command palette | `Kit/CommandPalette.lean` | `buildCommandPaletteWidget` |
| Context menu | `Kit/ContextMenu.lean` | `buildContextMenuPanels` |
| Media grid and thumbnail banks | `Kit/Media.lean` | `layoutMasonry`, `TwoTierImageBank` |
| Multi-selection | `Kit/Selection.lean` | `SelectionState` (`plainClick`, `shiftClick`, `toggleClick`) |

## Specifications

`lean/LeanUI/Spec/` has one file per area (layout, damage, focus, atlas, swapchain, selection, caret,
scroll reachability, pointer routing, ...). `Kernel.lean` and `V2Defs.lean` are the proven code; see the
README for what that does and does not cover and [`../TRUSTED.md`](../TRUSTED.md) for what is trusted.
