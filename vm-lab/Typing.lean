-- Appended to OrbDesktop.Main by build-typing. No Core connection or live producers.
open LeanUI OrbDesktop

def main (args : List String) : IO Unit := do
  let [w, h, s] := args | throw (IO.userError "expected logical width height scale120")
  let cfg : Runtime.RuntimeConfig := {
    width := w.toNat!, height := h.toNat!, scale120 := s.toNat!, title := "Typing lab" }
  let base := DesktopState.liveUnavailable true cfg.scale120
  let app : DesktopState := { base with
    screen := .missionTranscript
    connectionBinding := "offline"
    openMission := some "typing"
    missionCards := [{ (default : MissionSummaryCard) with
      widgetId := 211, missionId := "typing", title := "Typing lab", status := "running" }]
    liveTurns := buildLongTranscriptTurns 1000
    scroll := { pinned := true, topSub := 0 }
    sidebarRows := defaultSidebarRows .missionTranscript
    composer := base.composer.insertText "o" }
  let rt ← Runtime.openWindowRuntime cfg "lean-ui-typing" app
  let check := fun (r : Runtime.RuntimeState DesktopState) => do
    unless r.vulkan.backend == .vkInstanced do
      throw (IO.userError s!"Vulkan instancing required: {repr r.vulkan.fallbackReason}")
  check rt
  IO.eprintln s!"device {rt.vulkan.icdName}"
  let finished ← Runtime.runWindow rt desktopReducer (fun r => do
    let frame ← renderDesktopView r
    let some region := frame.2.find? (·.id == Widgets.composerViewportId)
      | throw (IO.userError "missing composer")
    unless r.app.openMission == some "typing" && r.app.screen == .missionTranscript &&
        !r.app.showsHistoryBanner && r.app.historyNextCursor.isNone &&
        r.app.liveTurns.length == 1000 && r.wayland.scale120 == cfg.scale120 do
      throw (IO.userError "wrong transcript or scale")
    let b := region.bounds
    -- An aborted swapchain presentation retries the same one-based slot.
    IO.eprintln s!"view {b.x} {b.y} {b.w} {b.h} {r.app.liveTurns.length} {r.wayland.scale120} {r.framesRendered + 1} {r.app.composer.text}"
    return frame)
    (fun r => do check r; return (r.app, none))
  Runtime.shutdownRuntime finished
