import ExecPolicyLoad32Code
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Bind the LOAD32 debit, stream read and conversion to rs_policy_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_load32_code : PolicyOp.Load32.Code code 5333 2318 := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
