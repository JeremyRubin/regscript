import ExecPolicyArgCode
import VerifierPolicyConst

/-! The ARG-specific instruction selects Machine.stream at +171. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_arg_code : PolicyOp.Arg.Code text 4778 2303 2216 := by
  refine ⟨policy_const_code, compact_leaf, take_leaf, ?_⟩
  intro op w
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
