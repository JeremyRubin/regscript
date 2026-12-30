import ExecPolicyArithResultStores
import ExecPolicyArithResultDispatch
import VerifierExecPolicy

/-! Check the secondary policy dispatch and the four expression
  results against the released text. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem policy_arith_result : PolicyOp.Arith.ResultCode code 4960 := by
  exact ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun wide _ _ => by cases wide <;> rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
