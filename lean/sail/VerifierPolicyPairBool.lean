import VerifierPolicyPair
import ExecPolicyPairBoolCode

/-! Check the fee and kind branch immediately following the two
  Boolean operand reads in the linked policy function. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pair_bool_code : PolicyOp.Pair.BoolCode code 4778 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
