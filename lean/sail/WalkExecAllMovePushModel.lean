import WalkExecAllSteps
import SourceRead

/-! Destination 15 writes to bank zero, retaining all existing values. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

def pushHead (st : State) (xs : Bytes) : Option State :=
  match st.banks with
  | [] => none
  | bank :: banks =>
    if bank.values.length < bank.shape.capacity ∧ bank.shape.accepts xs = true then
      some {st with banks := {bank with values := bank.values ++ [xs]} :: banks}
    else none

theorem pushHead.store (st : State) (xs : Bytes) :
    (do
      let (_, u) ← ReleaseMachine.write 15 xs {st with code := []}
      guard u.code.isEmpty
      return u) = pushHead {st with code := []} xs := by
  unfold ReleaseMachine.write pushHead
  cases st.banks with
  | nil => simp [ReleaseMachine.push, ReleaseMachine.bank, bind, StateT.bind]
  | cons bank banks =>
    have empty (v : State) : (liftM (none : Option (List Bytes)) :
        ReleaseMachine.Op (List Bytes)) v = none := rfl
    by_cases space : bank.values.length < bank.shape.capacity <;>
      cases accepts : bank.shape.accepts xs <;>
      simp [ReleaseMachine.push, ReleaseMachine.bank, ReleaseMachine.setBank,
        BankStorage.push, space, accepts, empty, guard, failure, pure, bind, StateT.bind] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
