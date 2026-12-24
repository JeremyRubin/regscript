import VerifierPooled
import InputAuthCode

/-! Check the declared pooled gate and authentication call in the linked release. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_auth : Input.AuthCode code inputBase := by
  constructor <;> intro op w <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
