import RegScript.CSource.Walk.Measure
import RegScript.ReleaseDepthWalk
import RegScript.CSourceReleaseReplay
import RegScript.DirectorySpans

namespace RegScript.CSource.DeclaredBody
open ReleaseControl Driver

structure Def where
  start : Nat
  bytes : Bytes
  peak : Depth

def Def.ofChecked {d : Directory} {reader : FrameReader} (x : ReleaseReplay.Definition d reader) : Def := ⟨x.start,x.bytes,x.summary.peak⟩

/-- The outer option records a defined C execution. The inner option
is the scanner's rejection or initialized descriptor. -/
def scanSource (scratch : Scratch) (d : Directory) (body : Nat × Bytes)
    (source : ReleaseScan.Source := ReleaseScan.standard) : Option (Option Def) :=
  (RoutineScan.measure (ScanEngine.step (ReleaseScan.decoder d (some body.1) source) body.2)
    (74*body.2.length+2) (Walk.start body.2 scratch ()) RoutineScan.zero).map
      (Option.map (Def.mk body.1 body.2))

theorem scanSource_eq (scratch : Scratch) (d : Directory) (body : Nat × Bytes) (size : body.2.length ≤ 4000000)
    (source : ReleaseScan.Source := ReleaseScan.standard) :
    scanSource scratch d body source = some ((ReleaseReplay.definition d body source.decode).map Def.ofChecked) := by
  obtain ⟨start,wire⟩ := body
  let decoder := ReleaseScan.decoder d (some start) source
  obtain ⟨t,run,_⟩ := ScanEngine.run_eq decoder wire scratch () size
  obtain ⟨visits,ran,good⟩ := RoutineWalk.scan d start wire scratch () size source
  have project : (ReleaseReplay.definition d (start,wire) source.decode).map Def.ofChecked =
      (routineUsing source.decode d (start,wire)).map (fun r => Def.mk start wire r.peak) := by
    unfold ReleaseReplay.definition
    split <;> rename_i h <;> exact (congrArg (Option.map (fun r : Routine => Def.mk start wire r.peak)) h).symm
  rw [project]
  unfold scanSource
  cases src : scan d (some start) wire source.decode with
  | invalid | success =>
    all_goals
      have no : routineUsing source.decode d (start,wire) = none := by simp [routineUsing,src]
      simp only [no,Option.map_none]
      have absent : visits = none := by rw [src] at good; cases visits <;> first | rfl | cases good
      subst visits
      rw [RoutineScan.measure_eq decoder wire _ _ _ _ _ run ran]
      rfl
  | code code =>
    obtain ⟨trace,calls,peaks⟩ := DepthWalk.maxima source d start wire scratch () size code src
    have measured := RoutineScan.measure_eq decoder wire _ _ _ _ _ run calls
    simp only [Option.map_some,peaks] at measured
    have checked : routineUsing source.decode d (start,wire) = some ⟨code,RoutineDepth.bounds (traceList ⟨0,0⟩ code)⟩ := by
      simp [routineUsing,src]
    rw [checked,measured]
    rfl

def definition (scratch : Scratch) (d : Directory) (body : Nat × Bytes)
    (source : ReleaseScan.Source := ReleaseScan.standard) : Option Def :=
  (scanSource scratch d body source).join

theorem definition_eq (scratch : Scratch) (d : Directory) (body : Nat × Bytes) (size : body.2.length ≤ 4000000)
    (source : ReleaseScan.Source := ReleaseScan.standard) :
    definition scratch d body source = (ReleaseReplay.definition d body source.decode).map Def.ofChecked := by
  rw [definition, scanSource_eq scratch d body size source]
  rfl

def scanStatus (scratch : Scratch) (d : Directory) (definition : Option Nat) (wire : Bytes)
    (source : ReleaseScan.Source := ReleaseScan.standard) : Driver.Status :=
  (ScanEngine.classify (ReleaseScan.decoder d definition source) wire scratch ()).1

theorem scanStatus_eq (scratch : Scratch) (d : Directory) (definition : Option Nat) (wire : Bytes)
    (size : wire.length ≤ 4000000) (source : ReleaseScan.Source := ReleaseScan.standard) :
    scanStatus scratch d definition wire source = Driver.scanTag (ReleaseRange.status (scan d definition wire source.decode).status) := by
  simp [scanStatus,ScanEngine.classify_eq _ _ _ _ size,ReleaseScan.decoder,ReleaseScan.root_part]

private def isMarker : Driver.Status → Bool
  | .marker => true
  | _ => false

def marker (scratch : Scratch) (d : Directory) (body : Nat × Bytes)
    (source : ReleaseScan.Source := ReleaseScan.standard) : Bool :=
  isMarker (scanStatus scratch d (some body.1) body.2 source)

private theorem marker_result (x : Parsed) :
    isMarker (Driver.scanTag (ReleaseRange.status x.status)) =
      match x with | .success => true | _ => false := by cases x <;> rfl

theorem marker_eq (scratch : Scratch) (d : Directory) (body : Nat × Bytes) (size : body.2.length ≤ 4000000)
    (source : ReleaseScan.Source := ReleaseScan.standard) :
    marker scratch d body source = ReleaseDirectory.routineMarker d body source.decode :=
  (congrArg isMarker (scanStatus_eq scratch d (some body.1) body.2 size source)).trans
    (marker_result (scan d (some body.1) body.2 source.decode))

def classify (scratch : Scratch) (d : Directory)
    (source : ReleaseScan.Source := ReleaseScan.standard) : Driver.Status :=
  scanStatus scratch d none d.main source

theorem classify_eq (scratch : Scratch) (d : Directory) (size : d.main.length ≤ 4000000)
    (source : ReleaseScan.Source := ReleaseScan.standard) :
    classify scratch d source = Driver.scanTag (ReleaseRange.status (scan d none d.main source.decode).status) :=
  scanStatus_eq scratch d none d.main size source

end RegScript.CSource.DeclaredBody
