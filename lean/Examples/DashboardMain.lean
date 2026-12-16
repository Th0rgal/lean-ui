import Examples.Dashboard
/-- `example-dashboard`: render the dashboard example's initial and scripted states to PNGs. -/
def main (args : List String) : IO UInt32 :=
  LeanUI.Headless.runExample Examples.Dashboard.demo args
