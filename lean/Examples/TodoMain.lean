import Examples.Todo
/-- `example-todo`: render the todo example's initial and scripted states to PNGs. -/
def main (args : List String) : IO UInt32 :=
  LeanUI.Headless.runExample Examples.Todo.demo args
