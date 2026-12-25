import VerifierPolicyPairEqual
import ExecPolicyPairEqualFinishCode

/-! Bind the memcmp call and both constant-result branches. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pair_equal_finish : PolicyOp.Pair.EqualFinish code 6361 := by
  constructor <;> intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
