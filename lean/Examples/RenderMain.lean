import Examples.Registry
/-!
# `lean-ui-render`: draw a scene to a PNG, or dump its widget tree and layout as JSON

```
lean-ui-render --list
lean-ui-render --scene todo --scale 2 --out todo.png
lean-ui-render --scene todo --events "click:11,text:Buy milk" --dump-layout
```
-/
open LeanUI.Headless in
def main (args : List String) : IO UInt32 := do
  match parseCli args with
  | .error e =>
    IO.eprintln e
    IO.eprintln usage
    return 2
  | .ok cli =>
    if cli.help then
      IO.println usage
      return 0
    if cli.list then
      for d in Examples.demos do
        IO.println s!"{d.name}\t{d.widthPx}x{d.heightPx}\t{d.summary}"
      return 0
    let some name := cli.scene
      | IO.eprintln "missing --scene <name> (see --list)"; IO.eprintln usage; return 2
    match Examples.demos.find? (·.name == name) with
    | none =>
      IO.eprintln s!"unknown scene '{name}'. Available: {", ".intercalate (Examples.demos.map (·.name))}"
      return 2
    | some d =>
      if cli.out.isNone && !cli.dumpTree && !cli.dumpLayout then
        IO.eprintln "nothing to do: pass --out <file.png> and/or --dump-tree / --dump-layout"
        return 2
      renderDemo d cli
