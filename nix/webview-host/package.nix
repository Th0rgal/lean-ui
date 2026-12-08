# leanui-webview-host: runs WPE WebKit out of process for LeanUI.WebView (zero-copy DMA-BUF Prim.image bridge).
# Built from the pinned `nixpkgs-wpe` package set so it shares WebKit's closure and glibc;
# pure-GPU LeanUI apps pay zero WebKit evaluation or build cost.
{
  lib,
  stdenv,
  pkg-config,
  wpewebkit,
  libxkbcommon,
  runCommand,
  makeFontsConf,
  fontconfig,
  dejavu_fonts,
  mesa,
}: let
  src = lib.fileset.toSource {
    root = ../..;
    fileset = lib.fileset.unions [
      ../../c/lean_ui_webview_proto.h
      ../../c/lean_ui_webview_ipc.h
      ../../c/lean_ui_webview_ipc.c
      ../../c/lean_ui_webview_spawn.c
      ../../webview-host
    ];
  };
  host = stdenv.mkDerivation {
    pname = "leanui-webview-host";
    version = "0.2.0";
    inherit src;
    nativeBuildInputs = [pkg-config];
    # WPEPlatform's public headers include xkbcommon, which wpe-platform-2.0.pc does not require.
    buildInputs = [wpewebkit libxkbcommon];
    buildPhase = ''
      runHook preBuild
      flags="-std=gnu11 -O2 -Wall -Wextra -Werror -Ic"
      $CC $flags webview-host/host_main.c webview-host/host_view.c webview-host/host_input.c webview-host/host_shell.c webview-host/host_locald.c webview-host/host_ime.c webview-host/host_clipboard.c webview-host/host_theme.c -o leanui-webview-host \
        $(pkg-config --cflags --libs wpe-webkit-2.0 wpe-platform-headless-2.0) -lm
      $CC $flags webview-host/test_host.c c/lean_ui_webview_ipc.c c/lean_ui_webview_spawn.c -o test-webview-host
      $CC $flags webview-host/test_shell.c c/lean_ui_webview_ipc.c c/lean_ui_webview_spawn.c -o test-webview-shell
      runHook postBuild
    '';
    installPhase = ''
      runHook preInstall
      install -Dm755 leanui-webview-host test-webview-host test-webview-shell -t "$out/bin"
      ln -s leanui-webview-host "$out/bin/orb-webview-host"
      runHook postInstall
    '';
    passthru.tests.e2e =
      runCommand "leanui-webview-host-e2e" {
        FONTCONFIG_FILE = makeFontsConf {
          fontDirectories = [dejavu_fonts];
          includes = ["${fontconfig.out}/etc/fonts/conf.d"];
        };
        __EGL_VENDOR_LIBRARY_FILENAMES = "${mesa}/share/glvnd/egl_vendor.d/50_mesa.json";
        LIBGL_ALWAYS_SOFTWARE = "1";
        WEBKIT_DISABLE_SANDBOX_THIS_IS_DANGEROUS = "1";
        LEANUI_WEBVIEW_HOST = "${host}/bin/leanui-webview-host";
        ORB_WEBVIEW_HOST = "${host}/bin/orb-webview-host";
      } ''
        export HOME="$TMPDIR" XDG_RUNTIME_DIR="$TMPDIR/run"
        mkdir -p "$XDG_RUNTIME_DIR" "$out"
        ${host}/bin/test-webview-host "$out/frame.ppm" | tee "$out/log"
        ${host}/bin/test-webview-shell | tee -a "$out/log"
      '';
    meta = {
      description = "Out-of-process WPE WebKit 2.54.3 zero-copy DMA-BUF host for LeanUI.WebView";
      platforms = lib.platforms.linux;
      mainProgram = "leanui-webview-host";
    };
  };
in
  host
