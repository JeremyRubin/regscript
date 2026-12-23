import RegScript.CSource.Walk.Measure
import RegScript.ReleaseDepthWalk
import RegScript.CSourceReleaseReplay
import RegScript.DirectorySpans

namespace RegScript.CSource.DeclaredBody
open ReleaseControl Driver

structure Def where
  bytes : Bytes
  peak : Depth

def Def.ofChecked (x : ReleaseReplay.Definition) : Def := ⟨x.bytes,x.summary.peak⟩

/-- The outer option records a defined C execution. The inner option
is the scanner's rejection or initialized descriptor. -/
def scanSource (scratch : Scratch) (wire : Bytes) : Option (Option Def) :=
  (RoutineScan.measure (ScanEngine.step (ReleaseScan.decoder emptyDirectory true) wire)
    (74*wire.length+2) (Walk.start wire scratch ()) RoutineScan.zero).map (Option.map (Def.mk wire))

theorem scanSource_eq (scratch : Scratch) (wire : Bytes) (size : wire.length ≤ 4000000) :
    scanSource scratch wire = some ((ReleaseReplay.definition wire).map Def.ofChecked) := by
  let d := emptyDirectory
  let decoder := ReleaseScan.decoder d true
  obtain ⟨t,run,_⟩ := ScanEngine.run_eq decoder wire scratch () size
  obtain ⟨visits,ran,good⟩ := RoutineWalk.scan d wire scratch () size
  have project : (ReleaseReplay.definition wire).map Def.ofChecked =
      (scanDefinition wire).map (fun r => Def.mk wire r.peak) := by
    unfold ReleaseReplay.definition
    split <;> rename_i h <;> exact (congrArg (Option.map (fun r : Routine => Def.mk wire r.peak)) h).symm
  rw [project]
  unfold scanSource
  cases src : scan d true wire with
  | invalid | success =>
    all_goals
      have no : scanDefinition wire = none := by simp [scanDefinition,routine,routineUsing,← show d = emptyDirectory from rfl,src]
      simp only [no,Option.map_none]
      have absent : visits = none := by rw [src] at good; cases visits <;> first | rfl | cases good
      subst visits
      rw [RoutineScan.measure_eq decoder wire _ _ _ _ _ run ran]
      rfl
  | code code =>
    obtain ⟨trace,calls,peaks⟩ := DepthWalk.maxima d wire scratch () size code src
    have measured := RoutineScan.measure_eq decoder wire _ _ _ _ _ run calls
    simp only [Option.map_some,peaks] at measured
    have checked : scanDefinition wire = some ⟨code,RoutineDepth.bounds (traceList ⟨0,0⟩ code)⟩ := by
      simp [scanDefinition,routine,routineUsing,← show d = emptyDirectory from rfl,src]
    rw [checked,measured]
    rfl

def definition (scratch : Scratch) (wire : Bytes) : Option Def := (scanSource scratch wire).join

theorem definition_eq (scratch : Scratch) (wire : Bytes) (size : wire.length ≤ 4000000) :
    definition scratch wire = (ReleaseReplay.definition wire).map Def.ofChecked := by
  rw [definition, scanSource_eq scratch wire size]
  rfl

def scanStatus (scratch : Scratch) (d : Directory) (definition : Bool) (wire : Bytes) : Driver.Status :=
  (ScanEngine.classify (ReleaseScan.decoder d definition) wire scratch ()).1

theorem scanStatus_eq (scratch : Scratch) (d : Directory) (definition : Bool) (wire : Bytes)
    (size : wire.length ≤ 4000000) :
    scanStatus scratch d definition wire = Driver.scanTag (ReleaseRange.status (scan d definition wire).status) := by
  simp [scanStatus,ScanEngine.classify_eq _ _ _ _ size,ReleaseScan.decoder,ReleaseScan.root_part]

private def isMarker : Driver.Status → Bool
  | .marker => true
  | _ => false

def marker (scratch : Scratch) (wire : Bytes) : Bool :=
  isMarker (scanStatus scratch emptyDirectory true wire)

private theorem marker_result (x : Parsed) :
    isMarker (Driver.scanTag (ReleaseRange.status x.status)) =
      match x with | .success => true | _ => false := by cases x <;> rfl

theorem marker_eq (scratch : Scratch) (wire : Bytes) (size : wire.length ≤ 4000000) :
    marker scratch wire = ReleaseDirectory.routineMarker wire :=
  (congrArg isMarker (scanStatus_eq scratch emptyDirectory true wire size)).trans
    (marker_result (scan emptyDirectory true wire))

def classify (scratch : Scratch) (d : Directory) : Driver.Status :=
  scanStatus scratch d false d.main

theorem classify_eq (scratch : Scratch) (d : Directory) (size : d.main.length ≤ 4000000) :
    classify scratch d = Driver.scanTag (ReleaseRange.status (scan d false d.main).status) :=
  scanStatus_eq scratch d false d.main size

end RegScript.CSource.DeclaredBody
