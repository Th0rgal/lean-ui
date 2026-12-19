{ lib
, stdenv
, fetchurl
, autoPatchelfHook
, pkg-config
, gnutar
, zstd
, clang
, lld
, binutils
, python3
, wayland
, libxkbcommon
, freetype
, harfbuzz
, fontconfig
, vulkan-loader
, mesa
}:

let
  leanVersion = lib.removeSuffix "\n" (lib.removePrefix "leanprover/lean4:v" (builtins.readFile ../lean/lean-toolchain));
  leanArchiveSpec = {
    x86_64-linux = {
      artifact = "lean-${leanVersion}-linux.tar.zst";
      sha256 = "dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1";
    };
    aarch64-linux = {
      artifact = "lean-${leanVersion}-linux_aarch64.tar.zst";
      sha256 = "58a922df91f3ffb084639f0cacc2cf370716c520a41d26c2a4da7e22fc31078f";
    };
  }.${stdenv.hostPlatform.system}
    or (throw "Unsupported system for Lean ${leanVersion}: ${stdenv.hostPlatform.system}");

  leanToolchain = stdenv.mkDerivation {
    pname = "lean4-bin";
    version = leanVersion;
    src = fetchurl {
      url = "https://github.com/leanprover/lean4/releases/download/v${leanVersion}/${leanArchiveSpec.artifact}";
      inherit (leanArchiveSpec) sha256;
    };
    nativeBuildInputs = [ gnutar zstd autoPatchelfHook ];
    buildInputs = [ stdenv.cc.cc.lib ];
    dontConfigure = true;
    dontBuild = true;
    unpackPhase = ''
      runHook preUnpack
      mkdir -p "$out"
      tar --zstd -xf "$src" --strip-components=1 -C "$out"
      runHook postUnpack
    '';
    installPhase = ''
      runHook preInstall
      test -x "$out/bin/lean"
      test -x "$out/bin/lake"
      runHook postInstall
    '';
  };

  src = lib.fileset.toSource {
    root = ../.;
    fileset = lib.fileset.unions [
      ../c
      ../lean
      ../scripts
      ../shaders
      ../turbo-lean.toml
    ];
  };
in
stdenv.mkDerivation {
  pname = "lean-ui";
  version = "0.2.0";
  inherit src;

  nativeBuildInputs = [ pkg-config clang lld binutils python3 ];
  buildInputs = [
    wayland
    libxkbcommon
    freetype
    harfbuzz
    fontconfig
    vulkan-loader
  ];

  dontConfigure = true;

  buildPhase = ''
    runHook preBuild
    export HOME="$TMPDIR/home"
    mkdir -p "$HOME"
    export LEAN_CC="${clang}/bin/clang"
    export LEAN_AR="${binutils}/bin/ar"
    export PATH="${leanToolchain}/bin:$PATH"
    export LEANUI_TEXT_CFLAGS="$(pkg-config --cflags freetype2 harfbuzz fontconfig)"
    export CPATH="$(pkg-config --cflags-only-I wayland-client xkbcommon freetype2 harfbuzz fontconfig | sed 's/-I//g; s/ /:/g')''${CPATH:+:$CPATH}"
    export LIBRARY_PATH="${leanToolchain}/lib:$(pkg-config --libs-only-L wayland-client xkbcommon freetype2 harfbuzz fontconfig | sed 's/-L//g; s/ /:/g')''${LIBRARY_PATH:+:$LIBRARY_PATH}"
    export LEAN_NUM_THREADS=2
    export SANDBOXED_ALLOW_RAW_LAKE=1
    python3 scripts/gen_turbo_lean_ffi.py --check
    for f in c/*.c; do
      LOC="$(wc -l < "$f" | tr -d ' ')"
      if [ "$LOC" -gt 220 ]; then
        echo "ERROR: $f exceeds 220 LOC cap ($LOC)" >&2
        exit 1
      fi
    done
    (cd lean && lake build LeanUI LeanUISpec LeanUIRuntime lean-ui-selftest orb-desktop-demo)
    if grep -q 'leanui-kit-goldens' lean/lakefile.lean; then
      (cd lean && lake build leanui-kit-goldens leanui-tokens)
    fi
    runHook postBuild
  '';

  doCheck = true;
  checkPhase = ''
    runHook preCheck
    export LD_LIBRARY_PATH="${lib.makeLibraryPath [ vulkan-loader mesa ]}"
    lvp="$(find ${mesa}/share/vulkan -name 'lvp_icd*.json' 2>/dev/null | head -n 1 || true)"
    if [ -n "$lvp" ]; then
      export VK_ICD_FILENAMES="$lvp"
      export LIBGL_ALWAYS_SOFTWARE=1
    fi
    lean/.lake/build/bin/lean-ui-selftest
    runHook postCheck
  '';

  installPhase = ''
    runHook preInstall
    mkdir -p "$out/bin" "$out/share/lean-ui"
    install -Dm0755 lean/.lake/build/bin/lean-ui-selftest "$out/bin/lean-ui-selftest"
    install -Dm0755 lean/.lake/build/bin/orb-desktop-demo "$out/bin/orb-desktop-demo"
    if [ -x lean/.lake/build/bin/leanui-kit-goldens ]; then
      install -Dm0755 lean/.lake/build/bin/leanui-kit-goldens "$out/bin/leanui-kit-goldens"
    fi
    if [ -x lean/.lake/build/bin/leanui-tokens ]; then
      install -Dm0755 lean/.lake/build/bin/leanui-tokens "$out/bin/leanui-tokens"
      "$out/bin/leanui-tokens" > "$out/share/lean-ui/tokens.json"
    fi
    runHook postInstall
  '';

  passthru = {
    inherit leanToolchain;
  };

  meta = with lib; {
    description = "GPU-accelerated Wayland + Vulkan UI framework written in Lean 4 (small C shims for system libraries), with LeanUI.Kit";
    homepage = "https://github.com/Th0rgal/lean-ui";
    license = licenses.mit;
    platforms = platforms.linux;
    mainProgram = "orb-desktop-demo";
  };
}
