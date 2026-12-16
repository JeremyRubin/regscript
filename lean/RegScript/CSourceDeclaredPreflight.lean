import RegScript.ReleaseDepthWalk
import RegScript.CSourceReleaseReplay
import RegScript.DirectorySpans

namespace RegScript.CSource.DeclaredBody
open ReleaseControl Driver

structure Def where
  bytes : Bytes
  peak : Depth

def Def.ofChecked (x : ReleaseReplay.Definition) : Def := ⟨x.bytes,x.summary.peak⟩

/-- The while loop in scan_deque_routine records its two maxima after each
continuing step. Only its current high-water marks survive an iteration. -/
def measure (step : Step.State μ → Option (Driver.Status × Step.State μ)) :
    Nat → Step.State μ → Depth → Option Depth
  | 0,_,_ => none
  | fuel+1,s,peak =>
    if RoutineWalk.pending s then do
      let (status,next) ← step s
      guard (status = .more)
      let v := RoutineWalk.depths next
      measure step fuel next ⟨max peak.loops v.loops,max peak.branches v.branches⟩
    else some peak

private theorem measure_eq (decoder : ScanEngine.Decoder) (wire : Bytes) (fuel : Nat)
    (s : Step.State μ) (tag : Driver.Status) (t : Step.State μ) (visits : Option (List Depth))
    (run : ScanEngine.run decoder wire fuel s = some (tag,t))
    (loop : RoutineWalk.Runs (ScanEngine.step decoder wire) s visits) (peak : Depth) :
    measure (ScanEngine.step decoder wire) fuel s peak = visits.map (RoutineDepth.bounds · peak) := by
  induction fuel generalizing s tag t visits peak with
  | zero => cases run
  | succ fuel ih =>
    cases loop with
    | done stop => simp [measure,stop,RoutineDepth.bounds]
    | fail more failed bad =>
      cases h : tag <;> simp [measure,more,failed,bad,guard,failure]
    | next more cont inner =>
      simp only [ScanEngine.run,cont,bind,Option.bind_some,if_true] at run
      simp only [measure,more,cont,bind,guard,if_true,pure,Option.bind_some]
      rw [ih _ _ _ _ run inner]
      simp only [Option.map_map]
      rfl

def definition (scratch : Scratch) (wire : Bytes) : Option Def :=
  (measure (ScanEngine.step (ReleaseScan.decoder emptyDirectory true) wire)
    (74*wire.length+2) (ScanEngine.start wire scratch ()) ⟨0,0⟩).map (Def.mk wire)

theorem definition_eq (scratch : Scratch) (wire : Bytes) (size : wire.length ≤ 4000000) :
    definition scratch wire = (ReleaseReplay.definition wire).map Def.ofChecked := by
  let d := emptyDirectory
  let decoder := ReleaseScan.decoder d true
  obtain ⟨t,run,_⟩ := ScanEngine.run_eq decoder wire scratch () size
  obtain ⟨visits,ran,good⟩ := RoutineWalk.scan d wire scratch () size
  have project : (ReleaseReplay.definition wire).map Def.ofChecked =
      (scanDefinition wire).map (fun r => Def.mk wire r.peak) := by
    unfold ReleaseReplay.definition
    split <;> rename_i h <;> exact (congrArg (Option.map (fun r : Routine => Def.mk wire r.peak)) h).symm
  rw [project]
  unfold definition
  cases src : scan d true wire with
  | invalid | success =>
    all_goals
      have no : scanDefinition wire = none := by simp [scanDefinition,routine,routineUsing,← show d = emptyDirectory from rfl,src]
      simp only [no,Option.map_none]
      have absent : visits = none := by rw [src] at good; cases visits <;> first | rfl | cases good
      subst visits
      exact congrArg (Option.map (Def.mk wire)) (measure_eq decoder wire _ _ _ _ _ run ran ⟨0,0⟩)
  | code code =>
    obtain ⟨trace,calls,peaks⟩ := DepthWalk.maxima d wire scratch () size code src
    have measured := measure_eq decoder wire _ _ _ _ _ run calls ⟨0,0⟩
    simp only [Option.map_some,peaks] at measured
    have checked : scanDefinition wire = some ⟨code,RoutineDepth.bounds (traceList ⟨0,0⟩ code)⟩ := by
      simp [scanDefinition,routine,routineUsing,← show d = emptyDirectory from rfl,src]
    rw [checked,measured]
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
