import VerifierPolicyPair
import ExecPolicyPairBoolCode
import RegScript.RV.Verifier.Indexed

/-! Check the kind branch following the two Boolean operand reads. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pair_bool_code : PolicyOp.Pair.BoolCode code 5342 := by
  constructor <;> intro op w <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
