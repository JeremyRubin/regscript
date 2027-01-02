import ExecPolicyPackCompactCode
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! The PACKCOMPACT paths of the linked rs_policy_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pack_compact_code : PolicyOp.Pack.Code code 5693 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
