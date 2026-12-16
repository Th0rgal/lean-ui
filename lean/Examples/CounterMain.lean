import Examples.Counter
/-- `example-counter`: render the counter example's initial and scripted states to PNGs. -/
def main (args : List String) : IO UInt32 :=
  LeanUI.Headless.runExample Examples.Counter.demo args
