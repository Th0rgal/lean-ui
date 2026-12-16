{
  description = "lean-ui: GPU-accelerated Wayland + Vulkan UI framework written in Lean 4 (small C shims for system libraries), with LeanUI.Kit and an optional WPE DMA-BUF host";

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
          # The pinned Lean toolchain (patched official release), also used by `nix develop`.
          lean4-bin = lean-ui.passthru.leanToolchain;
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

      # `nix develop` gives a shell where `scripts/build.sh` works as on Ubuntu: the pinned Lean
      # toolchain (lake, lean), a C compiler, the system libraries, git and bubblewrap (for
      # `turbo-lean pr-verify`) and Mesa lavapipe for software Vulkan. turbo-lean itself is not in
      # nixpkgs; install it with its install script (see README).
      devShells = forAllSystems (system:
        let
          pkgs = import nixpkgs { inherit system; };
          lean4-bin = self.packages.${system}.lean4-bin;
          libs = [ pkgs.wayland pkgs.libxkbcommon pkgs.freetype pkgs.harfbuzz pkgs.fontconfig ];
        in {
          default = pkgs.mkShell {
            packages = [
              lean4-bin
              pkgs.clang
              pkgs.lld
              pkgs.pkg-config
              pkgs.python3
              pkgs.git
              pkgs.bubblewrap
              pkgs.glslang
              pkgs.vulkan-headers
              pkgs.vulkan-loader
              pkgs.mesa
            ] ++ libs;
            TURBO_LEAN_EMIT_C = "1";
            LEAN_CC = "${pkgs.clang}/bin/clang";
            shellHook = ''
              export LEANUI_TEXT_CFLAGS="$(pkg-config --cflags freetype2 harfbuzz fontconfig)"
              export CPATH="$(pkg-config --cflags-only-I wayland-client xkbcommon freetype2 harfbuzz fontconfig | sed 's/-I//g; s/ /:/g')''${CPATH:+:$CPATH}"
              export LIBRARY_PATH="${lean4-bin}/lib:$(pkg-config --libs-only-L wayland-client xkbcommon freetype2 harfbuzz fontconfig | sed 's/-L//g; s/ /:/g')''${LIBRARY_PATH:+:$LIBRARY_PATH}"
              export LD_LIBRARY_PATH="${pkgs.lib.makeLibraryPath [ pkgs.vulkan-loader pkgs.mesa ]}''${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
              lvp="$(find ${pkgs.mesa}/share/vulkan -name 'lvp_icd*.json' 2>/dev/null | head -n 1 || true)"
              if [ -n "$lvp" ]; then export VK_ICD_FILENAMES="$lvp"; fi
            '';
          };
        });
    };
}
