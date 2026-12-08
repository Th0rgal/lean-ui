{
  description = "lean-ui — 100% Lean 4 GPU-accelerated Wayland + Vulkan UI framework + LeanUI.Kit + optional WPE DMA-BUF host";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    # Pinned nixpkgs for WPE WebKit 2.54.3 so pure-GPU apps pay zero WebKit cost and hybrid apps
    # reuse the prebuilt WPE closure without rebuilding WebKit on nixpkgs bumps.
    nixpkgs-wpe.url = "github:NixOS/nixpkgs/0bb2eedc20e4739f29e8045034f2828ad7054f8f";
  };

  outputs = { self, nixpkgs, nixpkgs-wpe }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" ];
      forAllSystems = nixpkgs.lib.genAttrs systems;
    in {
      packages = forAllSystems (system:
        let
          pkgs = import nixpkgs { inherit system; };
          wpePkgs = nixpkgs-wpe.legacyPackages.${system};
          lean-ui = pkgs.callPackage ./nix/package.nix { };
          wpewebkit = wpePkgs.callPackage ./nix/wpewebkit/package.nix { };
          leanui-webview-host = wpePkgs.callPackage ./nix/webview-host/package.nix { inherit wpewebkit; };
        in {
          inherit lean-ui wpewebkit leanui-webview-host;
          orb-webview-host = leanui-webview-host;
          default = lean-ui;
        });

      overlays.default = final: _prev:
        let
          sysPkgs = self.packages.${final.stdenv.hostPlatform.system};
        in {
          inherit (sysPkgs) lean-ui wpewebkit leanui-webview-host;
          orb-webview-host = sysPkgs.leanui-webview-host;
        };

      devShells = forAllSystems (system:
        let
          pkgs = import nixpkgs { inherit system; };
          lakeGuard = pkgs.writeShellScriptBin "lake" ''
            echo "error: raw 'lake' is forbidden by lean-ui AGENTS.md; use 'turbo-lean' instead." >&2
            exit 1
          '';
          elanGuard = pkgs.writeShellScriptBin "elan" ''
            echo "error: raw 'elan' is forbidden by lean-ui AGENTS.md; use the pinned toolchain via 'turbo-lean'." >&2
            exit 1
          '';
        in {
          default = pkgs.mkShell {
            buildInputs = [
              lakeGuard
              elanGuard
              pkgs.clang
              pkgs.lld
              pkgs.pkg-config
              pkgs.wayland
              pkgs.libxkbcommon
              pkgs.vulkan-loader
              pkgs.vulkan-headers
              pkgs.glslang
              pkgs.harfbuzz
              pkgs.freetype
              pkgs.fontconfig
            ];
            TURBO_LEAN_EMIT_C = "1";
            CC = "clang";
          };
        });
    };
}
