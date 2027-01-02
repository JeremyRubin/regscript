import ExecPolicyArgCode
import VerifierPolicyConst
import RegScript.RV.Verifier.Indexed

/-! The ARG-specific instruction selects Machine.stream at +160. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_arg_code : PolicyOp.Arg.Code text 5342 2414 2327 := by
  refine ⟨policy_const_code, compact_leaf, take_leaf, ?_⟩
  intro op w
  rw [← show code = loadLinked text 0 from rfl]
  rw [Indexed.replay_eq]
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
