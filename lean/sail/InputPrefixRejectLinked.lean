import VerifierPooled
import InputPrefixRejectCode

/-! Check verify_input's early size rejection against the release image. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_prefix_reject : Input.PrefixRejectCode code inputBase := by
  intro op w
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
