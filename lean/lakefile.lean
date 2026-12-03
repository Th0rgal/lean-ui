import Lake
open System Lake DSL

package «lean-ui» where
  version := v!"0.1.0"
  moreLinkArgs := #["-lwayland-client", "-lxkbcommon", "-lfreetype", "-lharfbuzz", "-lfontconfig", "-ldl"]

@[default_target]
lean_lib «LeanUI» where
  roots := #[`LeanUI, `LeanUI.Swapchain, `OrbDesktop.State, `OrbDesktop.Chrome, `OrbDesktop.Screens]
  leanOptions := #[⟨`warningAsError, true⟩]
  precompileModules := false

/-- Proof shards. Built separately so an open `sorry` never blocks the runtime library. -/
lean_lib «LeanUISpec» where
  roots := #[`LeanUI.Spec.LayoutSpec, `LeanUI.Spec.DamageSpec, `LeanUI.Spec.SceneDamageSpec, `LeanUI.Spec.FocusSpec, `LeanUI.Spec.AtlasSpec, `LeanUI.Spec.SwapchainSpec, `LeanUI.Spec.MutantSuite]
  precompileModules := false

/-- Native Wayland + Vulkan + HarfBuzz/FreeType runtime library (links against `c/lean_ui_*.o`). -/
lean_lib «LeanUIRuntime» where
  roots := #[`LeanUI.FFI, `LeanUI.Wayland, `LeanUI.Text, `LeanUI.Shaders, `LeanUI.VulkanStructs, `LeanUI.VulkanDevice, `LeanUI.VulkanSwapchain, `LeanUI.VulkanPipeline, `LeanUI.Vulkan, `LeanUI.Runtime, `LeanUI.Canary, `LeanUI.SelfTest, `OrbDesktop.Main]
  leanOptions := #[⟨`warningAsError, true⟩]
  precompileModules := false

-- C11 leaf shims in `../c` (each <= 220 LOC, `-std=gnu11 -O2 -Wall -Wextra -Werror`).

target lean_ui_wayland_o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "lean_ui_wayland.o"
  let cDir := pkg.dir / ".." / "c"
  let srcJob ← inputTextFile <| cDir / "lean_ui_wayland.c"
  let leanIncludeDir ← getLeanIncludeDir
  buildO oFile srcJob (#["-I", leanIncludeDir.toString, "-I", cDir.toString]) #["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC"] ((← IO.getEnv "LEAN_CC").getD "cc")

target lean_ui_text_o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "lean_ui_text.o"
  let cDir := pkg.dir / ".." / "c"
  let srcJob ← inputTextFile <| cDir / "lean_ui_text.c"
  let leanIncludeDir ← getLeanIncludeDir
  -- FreeType and HarfBuzz keep their headers in a subdirectory; LEANUI_TEXT_CFLAGS overrides
  -- the system locations (Nix store paths, a private sysroot).
  let textFlags : Array String :=
    match (← IO.getEnv "LEANUI_TEXT_CFLAGS") with
    | some f => ((f.splitOn " ").filter (· ≠ "")).toArray
    | none => #["-I/usr/include/freetype2", "-I/usr/include/harfbuzz"]
  buildO oFile srcJob (#["-I", leanIncludeDir.toString, "-I", cDir.toString] ++ textFlags) #["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC"] ((← IO.getEnv "LEAN_CC").getD "cc")

-- The CPU rasterizer helpers must round exactly like the shader: no fused multiply-add.
target lean_ui_vulkan_o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "lean_ui_vulkan.o"
  let cDir := pkg.dir / ".." / "c"
  let srcJob ← inputTextFile <| cDir / "lean_ui_vulkan.c"
  let leanIncludeDir ← getLeanIncludeDir
  buildO oFile srcJob (#["-I", leanIncludeDir.toString, "-I", cDir.toString]) #["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffp-contract=off", "-fPIC"] ((← IO.getEnv "LEAN_CC").getD "cc")

target lean_ui_vk_bridge_o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "lean_ui_vk_bridge.o"
  let cDir := pkg.dir / ".." / "c"
  let srcJob ← inputTextFile <| cDir / "lean_ui_vk_bridge.c"
  let leanIncludeDir ← getLeanIncludeDir
  buildO oFile srcJob (#["-I", leanIncludeDir.toString, "-I", cDir.toString]) #["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC"] ((← IO.getEnv "LEAN_CC").getD "cc")

extern_lib liblean_ui_c pkg := do
  let wlO ← lean_ui_wayland_o.fetch
  let txO ← lean_ui_text_o.fetch
  let vkO ← lean_ui_vulkan_o.fetch
  let vkBridgeO ← lean_ui_vk_bridge_o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "lean_ui_c") #[wlO, txO, vkO, vkBridgeO]

/-- Reference shell: `--headless-golden(-all)` PNG runner and `--bench`. -/
lean_exe «orb-desktop-demo» where
  root := `OrbDesktop.Main
  supportInterpreter := false

/-- Headless renderer self-test: `Prim.image` CPU texels and CPU vs Vulkan readback, including
DMA-BUF import (exit code 0 = pass). -/
lean_exe «lean-ui-selftest» where
  root := `LeanUI.SelfTest
  supportInterpreter := false
