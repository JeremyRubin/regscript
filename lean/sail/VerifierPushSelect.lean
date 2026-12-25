import VerifierPushFrame
import PushSelect

/-! Check both bank-zero availability branches at the linked entry. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem push_select : PushOp.Select code 4184 := by
  refine ⟨push_layout, ?_, ?_, ?_, ?_, ?_⟩ <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
