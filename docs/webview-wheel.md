# WPE host: contenteditable wheel routing

For a wheel over a `[contenteditable=true]` editor, dispatch one cancelable wheel at the hit element. If the editor consumes it, the host must not scroll either axis.

For each nonzero delta independently, walk from the editor through its ancestors, excluding `body` and `html`. The first element whose computed overflow on that axis is `auto`, `scroll` or `overlay` owns the delta. Clamp there: neither a short viewport nor an exhausted range permits chaining. Drop an unowned delta rather than scrolling the document.

For example, inside an `overflow:auto` viewport, a wrapper with `overflow-x:auto; overflow-y:hidden` owns X only. A vertical wheel moves the viewport. A diagonal wheel moves both elements; at the wrapper's right edge only the viewport's Y changes.

`webview-host/test_host.c` checks these offsets and the event count through the WPE input path. Run `nix build -L .#leanui-webview-host.tests.e2e` with the pinned WebKit available. These are executable checks, not a Lean proof. Native text controls and non-editor scroll chaining have separate policies.
