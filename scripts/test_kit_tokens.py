#!/usr/bin/env python3
"""Verify LeanUI.Kit tokens.json parity against locked ui-style tokens."""
import json
import sys
from pathlib import Path


def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("tokens.json")
    data = json.loads(path.read_text(encoding="utf-8"))

    assert data["schemaVersion"] == 2
    fonts = data["fonts"]
    assert fonts["uiSans"] == "IBM Plex Sans", fonts
    assert fonts["editorialSerif"] == "Michelangelus", fonts
    assert fonts["metricsMono"] == "Lilex", fonts
    assert "tnum" in fonts["monoOpenTypeFeatures"] and "calt" in fonts["monoOpenTypeFeatures"], fonts

    geom = data["geometry"]
    assert geom["sidebarDefaultPx"] == 220
    assert geom["sidebarMinPx"] == 160
    assert geom["sidebarMaxPx"] == 420
    assert geom["sidebarResizeGrabPx"] == 4
    assert geom["topbarHeightPx"] == 35
    assert geom["rowHeightPx"] == 30
    assert geom["rowRadiusFrostedPx"] == 9
    assert geom["focusBorderPx"] == 1
    assert geom["focusOuterHaloPx"] == 0
    assert geom["commandPaletteWidthPx"] == 560

    op_dark = data["presets"]["operational"]["dark"]
    assert op_dark["canvas"] == "#141414", op_dark
    assert op_dark["sidebar"] == "#121313C7", op_dark
    assert op_dark["sidebarAlphaByte"] == 0xC7, op_dark
    assert op_dark["border"] == "#2C2C2C", op_dark

    op_light = data["presets"]["operational"]["light"]
    assert op_light["canvas"] == "#FFFFFF", op_light
    assert op_light["sidebar"] == "#F6F6F4DB", op_light
    assert op_light["sidebarAlphaByte"] == 0xDB, op_light
    assert op_light["border"] == "#E0DFD9", op_light

    ed_dark = data["presets"]["editorial"]["dark"]
    assert ed_dark["canvas"] == "#131110", ed_dark
    assert ed_dark["sidebar"] == "#121313C7", ed_dark

    ed_light = data["presets"]["editorial"]["light"]
    assert ed_light["canvas"] == "#FBFAF6", ed_light
    assert ed_light["textPrimary"] == "#131110", ed_light
    assert ed_light["sidebar"] == "#F6F6F4DB", ed_light

    dr = data["presets"]["darkroom"]["dark"]
    assert dr["canvas"] == "#0B0B0C", dr

    print("[test_kit_tokens] ALL ui-style token parity assertions passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
