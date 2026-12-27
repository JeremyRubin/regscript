import ExecDigitsWrite
import VerifierLeaf

/-! Bind the DIGITS writer call and return to the linked verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem digits_write_code : BaseOp.DigitsWrite code 3851 3006 := by
  constructor <;> intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
