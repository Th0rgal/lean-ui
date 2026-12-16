import Examples.Counter
import Examples.Todo
import Examples.Dashboard
/-!
# The scenes `lean-ui-render` can draw

Add a `Demo` here to make it available as `lean-ui-render --scene <name>`.
-/
namespace Examples

def demos : List LeanUI.Headless.Demo := [Counter.demo, Todo.demo, Dashboard.demo]

end Examples
