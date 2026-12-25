import ExecDigitsWrite
import VerifierExecPolicy

/-! Bind the DIGITS writer call and return to the linked verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem digits_write_code : BaseOp.DigitsWrite code 5192 4027 := by
  constructor <;> intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
