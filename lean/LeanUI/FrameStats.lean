/-! Optional per-window instrumentation for the single-owner render loop. -/
namespace LeanUI.FrameStats

def baselineHeader := "t_ms poll_us render_us since_prev_us damage_px"
def header := baselineHeader ++
  " pump_us view_us shape_us layout_us scene_us vk_record_us vk_present_us cpu_pct t_ns"

/-- Decode either wire format. Legacy samples have no extension, even for the timestamp. -/
def parseRow (line : String) : Option (List Nat × Option (List (Option Nat))) := do
  let fields := line.splitToList Char.isWhitespace |>.filter (!·.isEmpty)
  guard (fields.length == 5 || fields.length == 14)
  let base ← (fields.take 5).mapM String.toNat?
  if fields.length == 5 then return (base, none)
  let extra ← (fields.drop 5).mapM fun s =>
    if s == "NA" then some none else s.toNat?.map some
  return (base, some extra)

structure Sample where
  pump : Nat := 0
  damage : Nat := 0
  view : Nat := 0
  shape : Option Nat := none
  layout : Option Nat := none
  scene : Option Nat := none
  record : Option Nat := none
  present : Option Nat := none
  endNs : Nat := 0

abbrev Probe := Option (IO.Ref Sample)

@[inline] def start (probe : Probe) : IO Nat :=
  if probe.isSome then IO.monoNanosNow else pure 0

/-- Accumulate disjoint intervals across all placed widgets, rounding only at output. -/
def addWidget (ref : IO.Ref Sample) (t0 t1 t2 t3 : Nat) : IO Unit :=
  ref.modify fun s => { s with
    shape := some (s.shape.getD 0 + (t1 - t0))
    layout := some (s.layout.getD 0 + (t2 - t1))
    scene := some (s.scene.getD 0 + (t3 - t2)) }

structure Log where
  handle : IO.FS.Handle
  cpuMicros : IO (Option Nat)
  sample : IO.Ref Sample
  previous : IO.Ref (Option (Nat × Option Nat))

def openLog (initCpuClock : IO (IO (Option Nat))) : IO (Option Log) := do
  match ← IO.getEnv "LEANUI_STATS" with
  | none | some "" | some "0" => return none
  | some v =>
    let dir := (← IO.getEnv "XDG_RUNTIME_DIR").getD "/tmp"
    let path := if v == "1" then s!"{dir}/leanui-stats.log" else v
    try
      let handle ← IO.FS.Handle.mk path .write
      handle.putStrLn header
      handle.flush
      return some { handle, cpuMicros := ← initCpuClock, sample := ← IO.mkRef {}, previous := ← IO.mkRef none }
    catch _ => return none

private def us (ns : Option Nat) := (ns.map fun n => toString (n / 1000)).getD "NA"

def Log.write (log : Log) (pollNs renderNs : Nat) : IO Unit := do
  let s ← log.sample.get
  let ticks ← log.cpuMicros
  let prev ← log.previous.get
  let since := s.endNs - (prev.map Prod.fst).getD s.endNs
  let cpu := match prev, ticks with
    | some (_, some a), some b =>
      if since > 0 && b ≥ a then toString ((b - a) * 100000 / since) else "NA"
    | _, _ => "NA"
  log.previous.set (some (s.endNs, ticks))
  log.handle.putStrLn (s!"{s.endNs / 1000000} {pollNs / 1000} {renderNs / 1000} {since / 1000} {s.damage}" ++
    s!" {s.pump / 1000} {s.view / 1000} {us s.shape} {us s.layout} {us s.scene}" ++
    s!" {us s.record} {us s.present} {cpu} {s.endNs}")
  log.handle.flush

end LeanUI.FrameStats
