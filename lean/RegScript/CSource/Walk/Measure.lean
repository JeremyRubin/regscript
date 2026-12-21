import RegScript.CSource.Walk.Depth
import RegScript.CSource.Walk.Start
import RegScript.CSourceRoutineWalk

namespace RegScript.CSource.RoutineScan
open RoutineDepth (Frames)

/-- A non-continuing status rejects immediately. Missing helper
semantics or an exhausted simulation budget leave no result. -/
def measure (step : Step.State μ → Option (Driver.Status × Step.State μ)) :
    Nat → Step.State μ → Frames → Option (Option Frames)
  | 0,_,_ => none
  | fuel+1,s,peak =>
    if selected.loop.pending 0 s.depth.toNat s.pos s.limit then do
      let (status,next) ← step s
      if selected.loop.reject status then return none
      measure step fuel next (record peak (observe next))
    else some (some peak)

private theorem measure_trace (decoder : ScanEngine.Decoder) (wire : Bytes) (fuel : Nat)
    (s : Step.State μ) (tag : Driver.Status) (t : Step.State μ) (visits : Option (List Frames))
    (run : ScanEngine.run decoder wire fuel s = some (tag,t))
    (loop : RoutineWalk.Runs (ScanEngine.step decoder wire) s visits) (peak : Frames) :
    measure (ScanEngine.step decoder wire) fuel s peak =
      some (visits.map (fun xs => xs.foldl record peak)) := by
  induction fuel generalizing s tag t visits peak with
  | zero => cases run
  | succ fuel ih =>
    have pending : selected.loop.pending 0 s.depth.toNat s.pos s.limit = RoutineWalk.pending s := by
      rw [selected_eq, pending_eq]; rfl
    cases loop with
    | done stop => simp [measure,pending,stop]
    | @fail _ _ status more failed bad =>
      have reject : selected.loop.reject status = true := by
        rw [← Bool.not_eq_false, selected_eq, reject_eq]
        exact bad
      simp [measure,pending,more,failed,reject]
    | next more cont inner =>
      simp only [ScanEngine.run,cont,bind,Option.bind_some,if_true] at run
      have good : selected.loop.reject .more = false := by rw [selected_eq, reject_eq]
      simp only [measure,pending,more,cont,bind,if_true,Option.bind_some,good,Bool.false_eq_true,if_false]
      rw [ih _ _ _ _ run inner]
      simp only [Option.map_map, observe, selected_eq, conditionals_eq]
      rfl

theorem measure_eq (decoder : ScanEngine.Decoder) (wire : Bytes) (fuel : Nat)
    (s : Step.State μ) (tag : Driver.Status) (t : Step.State μ) (visits : Option (List Frames))
    (run : ScanEngine.run decoder wire fuel s = some (tag,t))
    (loop : RoutineWalk.Runs (ScanEngine.step decoder wire) s visits) :
    measure (ScanEngine.step decoder wire) fuel s zero =
      some (visits.map (RoutineDepth.bounds · ⟨0,0⟩)) := by
  rw [measure_trace _ _ _ _ _ _ _ run loop]
  simp only [fold_eq,zero,selected_eq,initial_eq]

end RegScript.CSource.RoutineScan
