import VerifierPolicyPairEqual
import ExecPolicyPairEqualFinishCode
import RegScript.RV.Verifier.Indexed

/-! Bind the memcmp call and both constant-result branches. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pair_equal_finish : PolicyOp.Pair.EqualFinish code 5693 := by
  constructor <;> intros <;>
      first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
