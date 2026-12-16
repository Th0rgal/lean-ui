#!/usr/bin/env bash
# Install everything lean-ui needs on Ubuntu / Debian: system libraries, the Lean toolchain, turbo-lean.
#
#   scripts/setup-ubuntu.sh              # install what is missing (uses sudo for apt)
#   scripts/setup-ubuntu.sh --check      # only report what is missing; installs nothing
#   scripts/setup-ubuntu.sh --contributor  # also: Git >= 2.46 (for `turbo-lean pr-verify`) and bubblewrap
#
# Safe to re-run. Tested on Ubuntu 24.04. On other distributions install the equivalents of the
# packages listed below and run this script with --check to confirm.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
USER_PATH="$PATH"
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"

CHECK=0; CONTRIB=0
for a in "$@"; do
  case "$a" in
    --check) CHECK=1 ;;
    --contributor) CONTRIB=1 ;;
    -h|--help) sed -n '2,8p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "setup-ubuntu.sh: unknown option $a" >&2; exit 2 ;;
  esac
done

# Build: a C compiler + pkg-config + dev headers for the libraries the C shims link.
# Run: a Vulkan driver (Mesa lavapipe works without a GPU) and fonts for the text renderer.
PACKAGES=(build-essential pkg-config python3 curl git ca-certificates
          libwayland-dev libxkbcommon-dev libfreetype-dev libharfbuzz-dev libfontconfig1-dev
          libvulkan1 mesa-vulkan-drivers fonts-dejavu-core fonts-ibm-plex)

SUDO=""; [ "$(id -u)" -eq 0 ] || SUDO="sudo"
# `apt-get update` exits non-zero when ANY configured repository is unreachable or mid-sync, even one
# unrelated to lean-ui. Carry on with the package lists apt has: a package that is really missing makes
# the install that follows fail with a clear error.
apt_update() {
  $SUDO apt-get update -qq || echo "[setup] warning: apt-get update reported errors (see above); continuing" >&2
}
problems=0
note() { printf '  %-34s %s\n' "$1" "$2"; }
missing() { problems=$((problems + 1)); note "$1" "MISSING: $2"; }

git_ok() { [ "$(printf '%s\n2.46\n' "$(git --version | awk '{print $3}')" | sort -V | head -n1)" = "2.46" ]; }

if [ "$CHECK" = 0 ]; then
  command -v apt-get >/dev/null 2>&1 || {
    echo "setup-ubuntu.sh: apt-get not found. Install the equivalents of: ${PACKAGES[*]}" >&2
    echo "then re-run with --check." >&2
    exit 1
  }
  EXTRA=(); [ "$CONTRIB" = 1 ] && EXTRA+=(bubblewrap)
  echo "[setup] apt packages"
  apt_update
  $SUDO env DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends "${PACKAGES[@]}" "${EXTRA[@]}"

  if [ "$CONTRIB" = 1 ] && ! git_ok; then
    # `turbo-lean pr-verify` insists on Git >= 2.46 (Ubuntu 24.04 ships 2.43).
    echo "[setup] Git $(git --version | awk '{print $3}') is older than 2.46: adding ppa:git-core/ppa"
    $SUDO env DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends software-properties-common
    $SUDO add-apt-repository -y ppa:git-core/ppa
    apt_update
    $SUDO env DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends git
  fi

  if ! command -v elan >/dev/null 2>&1; then
    echo "[setup] elan"
    curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  fi
  TOOLCHAIN="$(cat "$ROOT/lean/lean-toolchain")"
  echo "[setup] Lean toolchain $TOOLCHAIN"
  elan toolchain install "$TOOLCHAIN"

  if ! command -v turbo-lean >/dev/null 2>&1; then
    echo "[setup] turbo-lean"
    curl -fsSL https://raw.githubusercontent.com/Th0rgal/turbo-lean/main/install.sh | sh
  fi
fi

echo "[check] environment"
for m in wayland-client xkbcommon freetype2 harfbuzz fontconfig; do
  pkg-config --exists "$m" 2>/dev/null && note "pkg-config $m" ok || missing "pkg-config $m" "install the -dev package (see PACKAGES in this script)"
done
command -v cc >/dev/null 2>&1 && note "C compiler" "$(cc --version | head -n1)" || missing "C compiler" "build-essential"
command -v lake >/dev/null 2>&1 && note "lake" "$(cd "$ROOT/lean" && lake --version 2>/dev/null | head -n1)" || missing "lake" "elan (https://github.com/leanprover/elan)"
want="$(cat "$ROOT/lean/lean-toolchain")"
if command -v elan >/dev/null 2>&1; then
  elan toolchain list 2>/dev/null | grep -q "$(printf '%s' "$want" | sed 's|.*:||')" \
    && note "Lean toolchain" "$want" || missing "Lean toolchain" "elan toolchain install $want"
fi
# Vulkan: the loader finds the ICD itself (lvp_icd.json on Ubuntu 24.04, lvp_icd.x86_64.json on older
# Mesa), so nothing needs exporting. Only complain about a stale VK_ICD_FILENAMES.
icd="$(ls /usr/share/vulkan/icd.d/lvp_icd*.json 2>/dev/null | head -n1 || true)"
[ -n "$icd" ] || icd="$(ls /usr/share/vulkan/icd.d/*.json /etc/vulkan/icd.d/*.json 2>/dev/null | head -n1 || true)"
if [ -n "$icd" ]; then note "Vulkan ICD" "$icd"; else missing "Vulkan ICD" "mesa-vulkan-drivers"; fi
if [ -n "${VK_ICD_FILENAMES:-}" ]; then
  IFS=: read -ra files <<<"$VK_ICD_FILENAMES"
  for f in "${files[@]}"; do
    [ -e "$f" ] || { problems=$((problems + 1)); note "VK_ICD_FILENAMES" "MISSING: $f does not exist; unset it or point it at $icd"; }
  done
fi
if fc-match "IBM Plex Sans" 2>/dev/null | grep -qi plex; then note "IBM Plex Sans" ok
elif fc-list 2>/dev/null | grep -qi dejavu; then note "fonts" "DejaVu fallback (install fonts-ibm-plex for the intended look)"
else missing "fonts" "fonts-dejavu-core fonts-ibm-plex (without a font no text is drawn)"; fi
command -v turbo-lean >/dev/null 2>&1 && note "turbo-lean" "$(turbo-lean --version 2>/dev/null | head -n1)" \
  || note "turbo-lean" "not installed (optional: faster builds, spec audit, pr-verify)"
if [ "$CONTRIB" = 1 ]; then
  git_ok && note "git >= 2.46" "$(git --version)" || missing "git >= 2.46" "re-run with --contributor on Ubuntu, or set TURBO_LEAN_GIT"
  command -v bwrap >/dev/null 2>&1 && note "bwrap" ok || missing "bwrap" "apt-get install bubblewrap"
  # Ubuntu 24.04 restricts unprivileged user namespaces; pr-verify's sandbox needs them.
  if [ "$(cat /proc/sys/kernel/apparmor_restrict_unprivileged_userns 2>/dev/null || echo 0)" = 1 ] \
     && ! bwrap --unshare-all --ro-bind / / true 2>/dev/null; then
    missing "user namespaces" "sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0"
  fi
fi

if [ "$problems" -ne 0 ]; then
  echo "[check] $problems problem(s) above." >&2
  exit 1
fi
echo "[check] all good. Next: scripts/build.sh && lean/.lake/build/bin/lean-ui-selftest"
case ":$USER_PATH:" in
  *":$HOME/.elan/bin:"*) ;;
  *) echo
     echo "[check] NOTE: this shell cannot see lake or turbo-lean yet. Run this now, and add it to ~/.bashrc:"
     echo "          export PATH=\"\$HOME/.elan/bin:\$HOME/.local/bin:\$PATH\""
     echo "        scripts/build.sh finds them without it; typing lake or turbo-lean yourself does not." ;;
esac
