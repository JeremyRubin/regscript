import VerifierPayment
import PolicyDataPush

/-! Bind the packed destination-15 tail call to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem push_route : PushOp.Route code 4027 4184 := by
  refine ⟨?_, ?_, by decide +kernel⟩ <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
