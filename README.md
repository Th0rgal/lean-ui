<p align="center">
  <img src="logo.svg" width="128" alt="lean-ui" />
</p>

<h1 align="center">lean-ui</h1>

<p align="center">
  <strong>Experimental GPU-accelerated desktop UI framework in pure Lean 4 (Wayland, Vulkan 1.3, HarfBuzz/FreeType).</strong>
</p>

<p align="center">
  <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <a href="https://github.com/Th0rgal/turbo-lean">turbo-lean</a> ·
  <a href="https://github.com/Th0rgal/lean-native">lean-native</a> ·
  <a href="https://github.com/Th0rgal/lean-sys">lean-sys</a> ·
  <b>lean-ui</b>
</p>

`lean-ui` lets you build native desktop applications in 100% Lean 4 (`v4.36.0`). Contrary to most formal verification projects, the goal is not security but instead **performance** (talking directly to your Wayland compositor and GPU instead of wrapping a browser) and **eliminating recurring UI bugs** by proving theorems on the exact code that lays out, scrolls, focuses, and redraws your windows.

> [!NOTE]
> `lean-ui` is highly experimental and fast-moving. It is not recommended as a stable general-purpose toolkit yet, though it already drives several daily-driver desktop applications.

## Use Cases

`lean-ui` was built to replace heavy Electron, Tauri, and GTK/WebKit wrappers across a personal Linux desktop stack:

- **Agent orchestration ([`Th0rgal/orb`](https://github.com/Th0rgal/orb))**: Low-latency streaming transcripts, command palettes (`Cmd+K`), diffs, and native chrome paired with an optional embedded web canvas.
- **Photo library & camera tethering ([`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos), [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge))**: Pure-GPU virtualized masonry grids (`VirtualMasonryGrid`), 2-tier LRU thumbnail banks, and 1D/2D multi-selection with zero browser overhead.
- **Notes & messaging ([`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) and personal communication apps)**: Variable-height virtualized timelines, multi-line text editors with full IME preedit and undo (`Composer`), and Markdown / LaTeX / voice workflows.

## How & Why It Works

### 1. Why it is fast

Standard cross-platform desktop frameworks (`Electron`, `Tauri`) put a full HTML/CSS/JS DOM between your state and the screen: every scroll, hover, or streaming token crosses a serialized IPC bridge and triggers browser style, layout, and compositor passes.

`lean-ui` cuts that entire layer out:
- **Direct Wayland + Vulkan 1.3**: Lean talks straight to `libwayland-client` and `Vulkan 1.3` (`~14 MiB` steady RSS, `~5.4 ms` cold frame). Rounded rects, `1px` hairline borders, shadows, clips, DMA-BUF textures, and shelf-packed `HarfBuzz`/`FreeType` glyph atlases coalesce into minimal draw batches (`coalesceDrawOps`) rendered in a single instanced 2D SDF pass ([`shaders/scene_sdf.glsl`](shaders/scene_sdf.glsl)).
- **Contiguous arena layout & zero idle work**: Flexbox runs over a flat `FlexArena` in fixed-point `1/64` px subpixel arithmetic (`Sub`). A hierarchical `DamageTree` culls clean subtrees and gates the Wayland frame callback on `needsRedraw`: when nothing changes on screen, `0` frames are scheduled (`0.0%` unfocused idle CPU).

### 2. Why you can prove theorems against UI bugs

An imperative, mutable DOM laid out in IEEE-754 floats is nearly impossible to reason about formally. `lean-ui` structures the UI engine so that formal proofs become straightforward and cheap:
- **Pure functions over exact integers**: Layout (`FlexArena`), fractional HiDPI scaling (`scale120` + `1/64` px `Sub`), hit-testing, focus transitions (`FocusState`), text caret placement, multi-selection, and damage propagation are **pure total Lean 4 functions over exact integers**, running in the same memory space as the rest of the application.
- **Proving the code that actually runs**: Because there is no JS or Rust rewrite boundary, the 16 specification shards in [`lean/LeanUI/Spec/`](lean/LeanUI/Spec/) (`303/303` tight specs, `0 sorryAx`, `0 native_decide`, paired with buggy-mutant refutations in `MutantSuite` and `MutantSuiteV2`) prove invariants directly on the shipped UI functions:
  - **No idle redraw loops** (`allClean_no_redraw`): a clean tree guarantees `needsRedraw = false`, ruling out background redraw spin by construction.
  - **No missed dirty pixels** (`cullSubtreeDamage_covers_px`): outward device-pixel rounding covers every mutated pixel across fractional HiDPI scales (`1.0x`, `1.5x`, `1.6x`, `2.0x`).
  - **No scroll jumps on live streams** (`VirtualList`, `FenwickHeightSpec`, `ScrollReachabilitySpec`): prepending or streaming variable-height items keeps the viewport anchor fixed pixel-for-pixel.
  - **No focus escapes or caret drift** (`FocusSpec`, `ClusterCaretSpec`, `SelectionSpec`): modal traps confine keyboard focus, and UTF-8 bytes, Unicode scalars, and `HarfBuzz` multi-char ligatures (`->`, `<=`) map accurately to visual caret and click positions.

## Architectural Choices

```text
WebView shell (Tauri / Electron):  App state ──(JSON IPC)──► JS / DOM / CSS ──► Browser compositor ──► Window
lean-ui (Pure Native):             Lean 4 state + layout + proofs ──► Vulkan 1.3 SDF + Glyph Atlas ──► Wayland
lean-ui (Hybrid WebView pane):     Lean 4 + Vulkan window ◄──(zero-copy DMA-BUF texture)── WPE WebKit host
```

1. **Pure Lean 4 + `<= 220` LOC C11 leaf shims (zero Rust, zero C++, zero GTK)**: All state machines, binary Wayland wire marshaling, Vulkan pipeline orchestration, widgets (`LeanUI.Widgets`), and app chrome (`LeanUI.Kit`) are written in Lean 4. C11 is restricted to 7 small leaf shims in [`c/`](c/) (`54` `@[extern]` bindings pinned in [`lean/turbo-lean.toml`](lean/turbo-lean.toml)) for `dlopen` trampolines, font shaping calls, and OS file descriptors.
2. **Inverted WebView (`LeanUI.WebView`, opt-in zero-copy GPU texture)**: In Tauri or Electron, the browser owns the window. `lean-ui` inverts this: Lean 4 + Vulkan always own the window, and pure-native apps never link or spawn WebKit (`0` browser cost). When one pane genuinely needs HTML/JS (live previews or web canvases), an isolated out-of-process, zero-GTK WPE WebKit host ([`webview-host/`](webview-host/)) exports Linux DMA-BUF frames zero-copy over `SOCK_SEQPACKET` into a Vulkan `Prim.image` quad underneath native `LeanUI` sidebars and `Cmd+K` overlays (with pane split and pointer grab verified in [`StagePartitionSpec.lean`](lean/LeanUI/Spec/StagePartitionSpec.lean) and [`PointerInputSpec.lean`](lean/LeanUI/Spec/PointerInputSpec.lean)).
3. **CPU reference rasterizer & explicit trust boundary**: The Lean kernel proves the pure layout, damage, focus, text, selection, and input state machines; the C11 shims, system Wayland/Vulkan/HarfBuzz/FreeType drivers, and optional WPE host sit in the trusted computing base. Actual GPU shader output is checked empirically against a built-in CPU reference rasterizer across 36 golden screens (`min SSIM = 0.999895` on `lavapipe`).
4. **Decoupled Lake targets ([`lean/lakefile.lean`](lean/lakefile.lean))**: Pure UI logic, widgets, and `LeanUI.Kit` (`LeanUI`, default target) build independently from native Wayland/Vulkan FFI (`LeanUIRuntime`), proof shards (`LeanUISpec`), and the headless golden/benchmark runner (`LeanUIDemo`).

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
| [`lean/LeanUI/`](lean/LeanUI/) | Core geometry (`Defs.lean`, `V2Defs.lean`), layout/damage kernels (`Kernel.lean`), Wayland client, text atlas, `WebView` client, and Vulkan/CPU renderers |
| [`lean/LeanUI/Widgets/`](lean/LeanUI/Widgets/) & [`Kit/`](lean/LeanUI/Kit/) | Reusable pure-Lean widgets (`VirtualList`, `RichText`, `CodeBlock`, `DiffViewer`, `Composer`, ...) and opinionated `AppShell` / theme kit |
| [`lean/LeanUI/Spec/`](lean/LeanUI/Spec/) | 16 kernel-checked specification shards and two-sided mutant refutation witnesses |
| [`c/`](c/) & [`shaders/`](shaders/) | 7 C11 leaf shims (`<= 220` LOC each, `-Wall -Wextra -Werror`) and GLSL → SPIR-V shaders |
| [`webview-host/`](webview-host/) & [`nix/`](nix/) | Optional out-of-process WPE WebKit DMA-BUF host and Nix packages (`lean-ui`, `leanui-webview-host`) |
| [`AGENTS.md`](AGENTS.md) & [`docs/ROADMAP_V2.md`](docs/ROADMAP_V2.md) | Architectural charter, Human Spec Cards, and benchmark / golden parity receipts |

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
