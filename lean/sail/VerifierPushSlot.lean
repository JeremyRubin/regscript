import VerifierPushWidth
import PushSlot

/-! Verify linked ring-index and slot-address calculations. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem push_slot : PushOp.SlotCode code 4184 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
