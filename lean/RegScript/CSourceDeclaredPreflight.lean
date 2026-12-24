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

def Def.ofChecked {d : Directory} (x : ReleaseReplay.Definition d) : Def := ⟨x.start,x.bytes,x.summary.peak⟩

/-- The outer option records a defined C execution. The inner option
is the scanner's rejection or initialized descriptor. -/
def scanSource (scratch : Scratch) (d : Directory) (body : Nat × Bytes) : Option (Option Def) :=
  (RoutineScan.measure (ScanEngine.step (ReleaseScan.decoder d (some body.1)) body.2)
    (74*body.2.length+2) (Walk.start body.2 scratch ()) RoutineScan.zero).map
      (Option.map (Def.mk body.1 body.2))

theorem scanSource_eq (scratch : Scratch) (d : Directory) (body : Nat × Bytes) (size : body.2.length ≤ 4000000) :
    scanSource scratch d body = some ((ReleaseReplay.definition d body).map Def.ofChecked) := by
  obtain ⟨start,wire⟩ := body
  let decoder := ReleaseScan.decoder d (some start)
  obtain ⟨t,run,_⟩ := ScanEngine.run_eq decoder wire scratch () size
  obtain ⟨visits,ran,good⟩ := RoutineWalk.scan d start wire scratch () size
  have project : (ReleaseReplay.definition d (start,wire)).map Def.ofChecked =
      (routine d (start,wire)).map (fun r => Def.mk start wire r.peak) := by
    unfold ReleaseReplay.definition
    split <;> rename_i h <;> exact (congrArg (Option.map (fun r : Routine => Def.mk start wire r.peak)) h).symm
  rw [project]
  unfold scanSource
  cases src : scan d (some start) wire with
  | invalid | success =>
    all_goals
      have no : routine d (start,wire) = none := by simp [routine,routineUsing,src]
      simp only [no,Option.map_none]
      have absent : visits = none := by rw [src] at good; cases visits <;> first | rfl | cases good
      subst visits
      rw [RoutineScan.measure_eq decoder wire _ _ _ _ _ run ran]
      rfl
  | code code =>
    obtain ⟨trace,calls,peaks⟩ := DepthWalk.maxima d start wire scratch () size code src
    have measured := RoutineScan.measure_eq decoder wire _ _ _ _ _ run calls
    simp only [Option.map_some,peaks] at measured
    have checked : routine d (start,wire) = some ⟨code,RoutineDepth.bounds (traceList ⟨0,0⟩ code)⟩ := by
      simp [routine,routineUsing,src]
    rw [checked,measured]
    rfl

def definition (scratch : Scratch) (d : Directory) (body : Nat × Bytes) : Option Def :=
  (scanSource scratch d body).join

theorem definition_eq (scratch : Scratch) (d : Directory) (body : Nat × Bytes) (size : body.2.length ≤ 4000000) :
    definition scratch d body = (ReleaseReplay.definition d body).map Def.ofChecked := by
  rw [definition, scanSource_eq scratch d body size]
  rfl

def scanStatus (scratch : Scratch) (d : Directory) (definition : Option Nat) (wire : Bytes) : Driver.Status :=
  (ScanEngine.classify (ReleaseScan.decoder d definition) wire scratch ()).1

theorem scanStatus_eq (scratch : Scratch) (d : Directory) (definition : Option Nat) (wire : Bytes)
    (size : wire.length ≤ 4000000) :
    scanStatus scratch d definition wire = Driver.scanTag (ReleaseRange.status (scan d definition wire).status) := by
  simp [scanStatus,ScanEngine.classify_eq _ _ _ _ size,ReleaseScan.decoder,ReleaseScan.root_part]

private def isMarker : Driver.Status → Bool
  | .marker => true
  | _ => false

def marker (scratch : Scratch) (d : Directory) (body : Nat × Bytes) : Bool :=
  isMarker (scanStatus scratch d (some body.1) body.2)

private theorem marker_result (x : Parsed) :
    isMarker (Driver.scanTag (ReleaseRange.status x.status)) =
      match x with | .success => true | _ => false := by cases x <;> rfl

theorem marker_eq (scratch : Scratch) (d : Directory) (body : Nat × Bytes) (size : body.2.length ≤ 4000000) :
    marker scratch d body = ReleaseDirectory.routineMarker d body :=
  (congrArg isMarker (scanStatus_eq scratch d (some body.1) body.2 size)).trans
    (marker_result (scan d (some body.1) body.2))

def classify (scratch : Scratch) (d : Directory) : Driver.Status :=
  scanStatus scratch d none d.main

theorem classify_eq (scratch : Scratch) (d : Directory) (size : d.main.length ≤ 4000000) :
    classify scratch d = Driver.scanTag (ReleaseRange.status (scan d none d.main).status) :=
  scanStatus_eq scratch d none d.main size

end RegScript.CSource.DeclaredBody
