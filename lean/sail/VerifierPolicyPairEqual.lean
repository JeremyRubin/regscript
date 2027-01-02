import VerifierPolicyPair
import ExecPolicyPairEqualCode
import RegScript.RV.Verifier.Indexed

/-! Match the EQUAL length selection, charge and unequal-length
  branch to the instructions after the two linked operand reads. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pair_equal_code : PolicyOp.Pair.EqualCode code 5693 := by
  constructor <;> intro op w <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
