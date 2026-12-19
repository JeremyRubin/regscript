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
  rw [Walk.start_eq]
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

def classify (scratch : Scratch) (d : Directory) : Driver.Status :=
  (ScanEngine.classify (ReleaseScan.decoder d false) d.main scratch ()).1

theorem classify_eq (scratch : Scratch) (d : Directory) (size : d.main.length ≤ 4000000) :
    classify scratch d = Driver.scanTag (ReleaseRange.status (scan d false d.main).status) := by
  have h := ReleaseScan.root_part d false d.main
  have obs (s : Wire.PreflightResult) : ReleaseRange.observed false s = s := by cases s <;> rfl
  rw [obs] at h
  simp [classify,ScanEngine.classify_eq _ _ _ _ size,ReleaseScan.decoder,h]

end RegScript.CSource.DeclaredBody
