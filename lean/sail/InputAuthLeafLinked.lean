import VerifierPooled
import InputAuthLeafCode

/-! Bind the control length, tag and bitmap tests to the release image. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_auth_leaf : Input.AuthLeafCode code inputBase := by
  constructor <;> intro op w <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
