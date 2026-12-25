import WalkExecBodyReplay
import WalkExecSingleFrame
import WalkExecReservedCall

/-! Predict success after the arguments from the routine guard,
  the combined instruction count and the original stream. -/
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

def RestoreFields (e : ReleaseControl.Effects ReleaseMachine.State) :=
  ∀ mask saved result, let restored := e.restore mask saved result
    restored.remaining = result.remaining ∧ restored.code = result.code ∧
      restored.stream = result.stream

theorem RestoreFields.keep (restore : RestoreFields e) (b : UInt8) (mask : Nat)
    (saved result : ReleaseMachine.State) :
    let restored := finishRecord e b mask saved result
    restored.remaining = result.remaining ∧ restored.code = result.code ∧
      restored.stream = result.stream := by
  unfold finishRecord
  split
  · exact restore _ _ _
  exact ⟨rfl, rfl, rfl⟩

theorem ReservedList.followedBy (ops : ReservedList wire n) (suffix : ReservedList rest j)
    (found : defs[i]? = some defn)
    (compiled : ReleaseControl.routineUsing ReleaseControl.frame dir (first,wire) = some defn)
    (inside : i < dir.routines.length)
    (dispatch : UnitDispatch e) (effects : ReservedEffects e)
    (routine : ReservedEffects (e.callee i)) (restore : RestoreFields e)
    (clean : st.code = []) (remaining : length = pos + st.stream.length)
    (room : rest.length ≤ fuel) (offset mask : Nat) (saved : ReleaseMachine.State) :
    ((ReleaseControl.invoke e defs [] 0 i st).bind fun result =>
      ReleaseReplay.range dir none e (ReleaseControl.invoke e defs) fuel offset ⟨0,0⟩ rest [] 0
        (finishRecord e b mask saved result)).any (·.stream.isEmpty) =
      reservedCallOK dir.routines.length defn.peak n j length pos (some st) := by
  rw [ops.invoke found compiled inside dispatch routine clean, reservedCallOK]
  split
  · rename_i pass
    obtain ⟨allowed, enough⟩ := pass
    obtain ⟨budget, code, stream⟩ := restore.keep b mask saved (afterUnits st n)
    have empty : (finishRecord e b mask saved (afterUnits st n)).code = [] := code.trans clean
    rw [Option.bind_some, suffix.range dispatch effects none _ [] 0 room empty, budget]
    rw [show (afterUnits st n).remaining = st.remaining-n from rfl]
    have done : st.stream.isEmpty = decide (pos = length) := by
      rw [remaining]
      cases st.stream <;> simp
    split
    · rename_i funded
      have both : n+j ≤ st.remaining := by omega
      simp only [Option.any, allowed, both, true_and]
      exact (congrArg List.isEmpty stream).trans done
    rename_i failed
    have short : ¬ n+j ≤ st.remaining := by omega
    simp [short, Option.any]
  rename_i failed
  have no : ¬ (Batch.admitted 0 dir.routines.length ⟨0,0⟩ defn.peak ∧
      n+j ≤ st.remaining ∧ pos = length) :=
    fun h => failed ⟨h.1, Nat.le_trans (Nat.le_add_right _ _) h.2.1⟩
  simp [no, Option.any]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
