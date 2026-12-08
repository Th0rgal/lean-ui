import LeanUI.Kit.Theme
/-!
# `leanui-tokens` — Deterministic `tokens.json` Exporter for `LeanUI.Kit.Theme`
-/

def main (args : List String) : IO UInt32 := do
  let json := LeanUI.Kit.Theme.emitTokensJson
  match args with
  | "--out" :: path :: _ =>
    IO.FS.writeFile path json
    return 0
  | _ =>
    IO.print json
    return 0
