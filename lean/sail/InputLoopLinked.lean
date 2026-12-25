import VerifierPooled
import InputLoopCode

/-! Match the witness sizing loop with the linked verify_input body. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_loop : Input.LoopCode code inputBase := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
