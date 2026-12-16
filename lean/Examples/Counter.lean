import LeanUI.Headless
/-!
# Counter: the smallest complete app

State is one integer. Three buttons change it. `view` is a pure function of the state, so a
screenshot is just `view theme state` laid out and rasterised (`LeanUI.Headless`).

```
scripts/build.sh --no-specs example-counter && lean/.lake/build/bin/example-counter --out /tmp/counter
```
-/
namespace Examples.Counter

open LeanUI
open LeanUI.Kit.Theme
open LeanUI.Kit.Toolbar
open LeanUI.Headless

structure State where
  count : Int := 0

/-- Widget ids double as the scripted-click targets (`--events click:2`). -/
def decrementId : Nat := 1
def incrementId : Nat := 2
def resetId : Nat := 3

def update (s : State) : Event → State
  | .activate id =>
    if id == decrementId then { s with count := s.count - 1 }
    else if id == incrementId then { s with count := s.count + 1 }
    else if id == resetId then { s with count := 0 }
    else s
  | _ => s

def view (theme : Theme) (s : State) : WidgetNode :=
  let pal := theme.palette
  let heading := measuredLabel (pxToSub 16) [unshapedRun (captionText theme pal.textMuted 500) "COUNTER"]
  let value :=
    measuredLabel (pxToSub 64) [unshapedRun (tabularMonoText theme 56 64 pal.textStrong) (toString s.count)]
  let buttons :=
    WidgetNode.box (BoxStyle.row (pxToSub 8) |>.withAlign .center)
      [ buildActionPill theme { widgetId := decrementId, label := "−1" },
        buildActionPill theme { widgetId := incrementId, label := "+1", variant := .primary },
        buildActionPill theme { widgetId := resetId, label := "Reset", variant := .quiet } ]
  WidgetNode.box
    (BoxStyle.col (pxToSub 14)
      |>.withAlign .center |>.withJustify .center
      |>.withFixedSize (pxToSub 480) (pxToSub 280)
      |>.withBg pal.canvas)
    [heading, value, buttons]

def app : App State := { init := {}, update, view }

/-- Three increments, then one decrement: the "after" screenshot shows `2`. -/
def demo : Demo :=
  Demo.ofApp "counter" "A counter with increment, decrement and reset buttons." app 480 280
    ["click:2", "click:2", "click:2", "click:1"]

end Examples.Counter
