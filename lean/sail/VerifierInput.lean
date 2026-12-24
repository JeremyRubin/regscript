import VerifierPooled
import InputReturn

/-! Check verify_input's return against the linked release image. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_return : Input.ReturnCode code inputBase := by
  intro op w
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
