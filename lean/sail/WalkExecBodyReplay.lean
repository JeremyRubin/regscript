import WalkExecReservedReplay

/-! Replay a reserved routine with the same invocation guard used
  by the linked push. The body cannot recursively call another
  definition, so one level of invocation fuel suffices. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open ReleaseBatch

variable {dir : ReleaseControl.Directory} {program bs rest wire stream : Bytes}
  {cost n j i first pos length fuel : Nat} {b id arity : UInt8} {args : List Arg}
  {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State} {st final : ReleaseMachine.State}
  {defs : List ReleaseControl.Routine} {defn : ReleaseControl.Routine}

theorem ReservedList.invoke (ops : ReservedList wire n)
    (found : defs[i]? = some defn)
    (compiled : ReleaseControl.routineUsing ReleaseControl.frame dir (first,wire) = some defn)
    (inside : i < dir.routines.length)
    (dispatch : UnitDispatch e) (effects : ReservedEffects (e.callee i))
    (clean : st.code = []) :
    ReleaseControl.invoke e defs [] 0 i st =
      if Batch.admitted 0 dir.routines.length ⟨0,0⟩ defn.peak ∧ n ≤ st.remaining then
        some (afterUnits st n) else none := by
  have room := (List.getElem?_eq_some_iff.mp found).choose
  have count : 0 < dir.routines.length := Nat.lt_of_le_of_lt (Nat.zero_le _) inside
  unfold ReleaseControl.routineUsing at compiled
  cases read : ReleaseControl.scan dir (some first) wire ReleaseControl.frame with
  | invalid | success => rw [read] at compiled; contradiction
  | code code =>
    rw [read] at compiled
    cases compiled
    unfold ReleaseControl.invoke
    cases fuel : defs.length with
    | zero => omega
    | succ k =>
      rw [ReleaseControl.invokeFuel, found]
      simp only [bind, Option.bind_some, guard, List.length_nil, Batch.admitted, count, true_and]
      split
      · rename_i pass
        simp only [pure, Option.bind_some, pass, true_and]
        rw [ReleaseReplay.range_eq dir (some first) _ _ wire.length 0 ⟨0,0⟩ wire [] code read]
        simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some]
        exact ops.range (e := e.callee i) dispatch effects _ _ _ _ (Nat.le_refl _) clean
      rename_i failed
      rw [if_neg (fun h => failed h.1)]
      rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
