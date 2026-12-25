import ExecDigitsChargeCode
import VerifierExecPolicy

/-! Check the packed DIGITS setup, bounds, and debit on the linked release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem digits_charge_code : BaseOp.DigitsCharge code 5192 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
