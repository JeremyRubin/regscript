import VerifierLeaf
import ExecPolicyEntry

/-! Bind the policy executor to its checked code and jump table. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_layout : PolicyOp.Layout code 6361 := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_entry : PolicyOp.Entry code 6361 := by
  refine ⟨policy_layout, ?_, ?_⟩ <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
