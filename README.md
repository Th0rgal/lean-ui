<h1 align="center">lean-ui</h1>

<p align="center">
  <strong>GPU-accelerated native desktop UI framework in 100% Lean 4 (Wayland, Vulkan 1.3 SDF, HarfBuzz/FreeType).</strong>
</p>

<p align="center">
  <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <a href="https://github.com/Th0rgal/turbo-lean">turbo-lean</a> ·
  <a href="https://github.com/Th0rgal/lean-native">lean-native</a> ·
  <a href="https://github.com/Th0rgal/lean-sys">lean-sys</a> ·
  <b>lean-ui</b>
</p>

`lean-ui` is a GPUI-inspired desktop UI engine written in Lean 4 (`v4.36.0`) with zero Rust, zero C++, and zero GTK or Electron dependencies. Application state, formal UI contracts, Flexbox layout, dirty-subtree damage culling, text shaping, and Vulkan 1.3 rendering all run in the same Lean 4 process through thin C11 leaf shims (`<= 220` LOC each).

## Native GPU Rendering vs. WebView Shells (Tauri / Electron)

```text
WebView shell (Tauri / Electron):  App state ──(JSON IPC)──► JS / DOM / CSS ──► Browser compositor ──► Window
lean-ui (Pure Native):             Lean 4 state + layout + proofs ──► Vulkan 1.3 SDF + Glyph Atlas ──► Wayland
lean-ui (Hybrid WebView pane):     Lean 4 + Vulkan window ◄──(zero-copy DMA-BUF texture)── WPE WebKit host
```

| Approach | Who Owns the Window & Pixels | State & IPC Boundary | WebView Cost |
| :--- | :--- | :--- | :--- |
| **Electron / Tauri** | A browser WebView renders the whole window via HTML/CSS/DOM. | UI lives in JS/TS and talks to native backend code over serialized JSON IPC. | Always loaded for every window, even for static chrome or lists. |
| **`lean-ui` (Pure Native)** | Lean 4 talks directly to Wayland, HarfBuzz/FreeType, and Vulkan 1.3 (`~14 MiB` RSS, `~5.4 ms` cold frame, `0` idle redraws). | **None.** Reducers, layout, scroll, focus, and formal proofs share one Lean 4 memory space. | **Zero.** WebKit is neither linked nor spawned. |
| **`lean-ui` + `LeanUI.WebView` (Hybrid)** | Lean 4 + Vulkan still own the window, native chrome, and overlays; WebKit is just a scene texture (`Prim.image`). | Native chrome stays pure Lean 4; an isolated WPE WebKit host exports zero-copy Linux DMA-BUF frames over `SOCK_SEQPACKET`. | **Pay-per-pane.** Loaded out-of-process only when a view creates a `WebView`. |

In Tauri or Electron, **the browser is the application shell** and calls out to native code. `lean-ui` inverts this:
- **Native by default**: Sidebars, virtualized timelines, editors, diffs, command palettes (`Cmd+K`), and modals render directly on the GPU via `lean-ui`'s instanced Vulkan 2D SDF pipeline and HarfBuzz glyph atlas. Because there is no JS/DOM layer in between, the Lean 4 kernel proves invariants (no layout jumps on scroll, modal focus confinement, caret-to-glyph fidelity, dirty-rect coverage) on the actual UI code.
- **Zero-copy WebView when a pane needs the web**: When an application wants an embedded web canvas or live preview (`Orb`, `Scribe`), `LeanUI.WebView` spawns an optional, zero-GTK WPE WebKit process ([`webview-host/`](webview-host/)) and imports its premultiplied DMA-BUFs directly into Vulkan without CPU pixel copies. Native `LeanUI` modals and palettes composite cleanly on top of the web surface, with stage partitioning, fractional HiDPI coordinates, and cross-pane pointer grabs verified in Lean ([`StagePartitionSpec.lean`](lean/LeanUI/Spec/StagePartitionSpec.lean), [`PointerInputSpec.lean`](lean/LeanUI/Spec/PointerInputSpec.lean)).

## Capabilities

- **GPU SDF Scene, Layout & Text Engine**: Subpixel `1/64` px and fractional `scale120` geometry, flat-arena Flexbox (`FlexArena`), hierarchical dirty-subtree culling (`DamageTree`, `0` redraws when quiescent), `HarfBuzz` + `FreeType 2` shaping into a shelf-packed R8/BGRA8 glyph and color-emoji atlas, and instanced `Vulkan 1.3` 2D SDF rendering ([`shaders/scene_sdf.glsl`](shaders/scene_sdf.glsl), [`shaders/blur_box.comp.glsl`](shaders/blur_box.comp.glsl)) with draw-batch coalescing and Linux DMA-BUF texture import.
- **`LeanUI.Widgets` & `LeanUI.Kit`**: Reusable pure-Lean widgets (`VirtualList` with `FenwickHeightIndex` variable-height subpixel scroll, `RichText`, `CodeBlock`, `DiffViewer`, `MermaidSvg`, `Overlays`, `SidebarTree`, `Composer` with IME preedit and undo) plus an opinionated desktop shell kit (`AppShell`, `Toolbar`, `CommandPalette`, `ContextMenu`, 1D/2D `Selection`, `Media` masonry grid, vector `Icons`, and dark/light theme tokens).
- **Deterministic Headless Parity**: Built-in CPU reference rasterizer and RFC 1950/1951 PNG encoder checked against Vulkan (`lavapipe`) offscreen readback across 36 reference screens (`min SSIM = 0.999895`), plus a deterministic RGBA8 software fallback for `LeanUI.WebView` in headless CI.

## Modular Lake Targets ([`lean/lakefile.lean`](lean/lakefile.lean))

| Target | Default | Purpose |
| :--- | :---: | :--- |
| `LeanUI` | **Yes** (`@[default_target]`) | Pure Lean core geometry (`1/64` logical subpixel & `scale120`), `Kernel`, `V2Defs` (`FlexArena`, `DamageTree`, `LruCache`), `Style`, `Layout`, `Scene`, `Swapchain`, `Widgets.*`, `WebView.Session`, and `LeanUI.Kit`. |
| `LeanUIRuntime` | Opt-in | Native Wayland, XKB/IME, HarfBuzz/FreeType, Vulkan 1.3 SDF, DMA-BUF, and `WebView` runtime linked against `liblean_ui_c.a`. |
| `LeanUISpec` | Opt-in | 16 plain Lean 4 specification shards (`303/303` tight specs, `0 sorryAx`, `0 native_decide`) and two-sided mutant suites. |
| `LeanUIDemo` | Opt-in | Isolated reference desktop shell (`orb-desktop-demo` headless golden generator and benchmark runner). |
| `lean-ui-selftest` | Opt-in | Headless CPU-vs-Vulkan readback, `Prim.image`, `WebView` fallback, and `memfd` DMA-BUF import self-test. |
| `leanui-tokens` / `leanui-kit-goldens` | Opt-in | Deterministic `tokens.json` exporter and Dark/Light PNG golden suite for `LeanUI.Kit`. |

## Quick Start

Requires Lean `v4.36.0`, `clang`, and development headers for `wayland-client`, `xkbcommon`, `vulkan`, `freetype2`, `harfbuzz`, and `fontconfig` (provided automatically by `nix develop`).

```bash
# 1. Hydrate prebuilt .olean artifacts from the rolling cache, then build core + specs
turbo-lean cache pull --project-dir lean
turbo-lean build LeanUI LeanUISpec LeanUIRuntime --project-dir lean
# (Stock fallback without turbo-lean: `cd lean && lake build LeanUI LeanUISpec LeanUIRuntime`)

# 2. Audit all 16 formal specification shards (303/303 tight, 0 sorryAx, 0 native_decide)
turbo-lean --json audit-spec --require-nonempty lean/LeanUI/Spec/*.lean

# 3. Run the headless CPU-vs-Vulkan + DMA-BUF + WebView self-test
(cd lean && lake build lean-ui-selftest)
LEANUI_REQUIRE_GPU=1 lean/.lake/build/bin/lean-ui-selftest

# 4. Render the 36 reference desktop goldens
(cd lean && lake build orb-desktop-demo)
lean/.lake/build/bin/orb-desktop-demo --headless-golden-all /tmp/goldens
```

## Where Things Are

| Path | Contents |
| :--- | :--- |
| [`lean/LeanUI/`](lean/LeanUI/) | Core types (`Defs.lean`, `V2Defs.lean`), layout/hit-test/damage kernels (`Kernel.lean`), Wayland wire client, text atlas, `WebView` client, and Vulkan/CPU renderers |
| [`lean/LeanUI/Widgets/`](lean/LeanUI/Widgets/) | Shared pure-Lean widgets (`VirtualList`, `FenwickHeightIndex`, `RichText`, `CodeBlock`, `DiffViewer`, `MermaidSvg`, `Overlays`, `Composer`, `SidebarTree`) |
| [`lean/LeanUI/Kit/`](lean/LeanUI/Kit/) | Desktop application shell, theme presets, vector icons, multi-selection, menus, command palette, and media grid |
| [`lean/LeanUI/Spec/`](lean/LeanUI/Spec/) | 16 kernel-checked specification shards and mutant refutation witnesses |
| [`c/`](c/) & [`shaders/`](shaders/) | 7 C11 leaf shims (`<= 220` LOC each, `-Wall -Wextra -Werror`) and GLSL → SPIR-V shaders |
| [`webview-host/`](webview-host/) & [`nix/`](nix/) | Optional out-of-process WPE WebKit DMA-BUF host and Nix packages (`lean-ui`, `leanui-webview-host`) |
| [`AGENTS.md`](AGENTS.md) & [`docs/ROADMAP_V2.md`](docs/ROADMAP_V2.md) | Architectural charter, Human Spec Cards, and benchmark / golden parity receipts |

## What Is Proved / What Is Trusted

- **Proved in the Lean 4 kernel ([`lean/LeanUI/Spec/`](lean/LeanUI/Spec/), `303/303` tight, `0 sorryAx`, `0 native_decide`)**:
  - Flexbox space distribution, min/max clamping redistribution, and outward device-pixel damage rounding (`LayoutSpec`, `EngineV2Spec`).
  - Pointwise dirty-rect and subtree damage coverage, stable-node scene diffing, and zero-redraw idle quiescence (`DamageSpec`, `SceneDamageSpec`, `EngineV2Spec`).
  - Single focus ownership, modal focus-trap confinement, and quiet `1px` focus borders (`FocusSpec`, `WidgetKitSpec`).
  - Shelf-packed glyph atlas non-overlap and bounded LRU cache soundness under per-trace `CollisionFreeOn` (`AtlasSpec`, `EngineV2Spec`).
  - UTF-8 byte to Unicode scalar and subdivided HarfBuzz ligature caret mapping (`ClusterCaretSpec`), Fenwick variable-height scroll reachability (`FenwickHeightSpec`, `ScrollReachabilitySpec`), shipped `ComposerBuffer` IME/undo invariants (`WidgetKitSpec`), polymorphic 1D/2D multi-selection (`SelectionSpec`), swapchain state transitions (`SwapchainSpec`), and native-sidebar/WebView stage partitioning plus pointer grab/click invariants (`StagePartitionSpec`, `PointerInputSpec`).
  - Two-sided negative witnesses refuting plausible buggy mutants (`MutantSuite`, `MutantSuiteV2`).
- **Trusted computing base (outside kernel proofs)**:
  - The Lean 4 kernel/compiler, the 7 C11 leaf shims in [`c/`](c/) (`54` `@[extern]` bindings pinned in [`lean/turbo-lean.toml`](lean/turbo-lean.toml)), system Wayland/Vulkan/HarfBuzz/FreeType libraries, and the optional [`webview-host/`](webview-host/) WPE process when used. GPU pixel fidelity against the CPU reference is validated empirically via `lean-ui-selftest` and [`scripts/diff_goldens.py`](scripts/diff_goldens.py) (`SSIM >= 0.985`), not proved in-kernel.

## The Verity Lean Stack

`lean-ui` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)**, an open-source Lean 4 toolchain, runtime, compiler, and verified application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed incremental Lean 4 build DAG engine, rolling GitHub Release CAS sync (`turbo-lean cache pull` / `push`), shared-RAM CoW Zygote MCP workers, sandboxed `pr-verify` / `ci-verify` with `[verify] protected_paths`, and `audit-spec --proved-runs` / `spec-card` / CPU `fast-check` |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | Standalone formally verified optimizing compiler backend (`Lean.Compiler.LCNF` → `LNIR0` → `LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, offline `lean-native optimize` with `@[csimp]` certs, plus opt-in Metal/CUDA/TPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & wire runtime (crash-atomic WAL/CAS/LSM storage, `ShmRing` IPC, zero-copy JSON/JSON-RPC 2.0, HTTP/1.1 Keep-Alive, Landlock sandboxing, and unboxed C-ABI safety gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) *(this repo)* | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType, `LeanUI.Kit`, optional WPE DMA-BUF WebView) with `303/303` kernel-checked layout, damage, focus, text, selection, and widget specifications |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform (`OrbCore`, `OrbNode`, `OrbLocald`) backed by a formal Lean 4 decision kernel (`Orb/Kernel.lean`), native desktop shell, and Jetpack Compose Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential validation |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Standalone in-process Lean 4 multimedia engine (`lffmpeg` / `LeanAV`) with formally verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X-series camera bridge built on `lean-sys`, `lean-ui` desktop shells, and Jetpack Compose Android clients |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald`, and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor for `leanVM-b` (`LSC-1` and Tiny Tapeout SKY130 `LSC-1µ`) |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are mechanically triaged into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (30-second Spec Brief + `CODEOWNERS` review):

```bash
turbo-lean cache pull --project-dir lean && turbo-lean pr-verify --project-dir lean
```

[Find available work, see who has claimed it, or request a maintainer decision.](CONTRIBUTING.md#start-here)
