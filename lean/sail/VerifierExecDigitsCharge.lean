import RegScript.RV.Verifier.Indexed
import ExecDigitsChargeCode
import VerifierLeaf

/-! Check the packed DIGITS setup, bounds, and debit on the linked release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem digits_charge_code : BaseOp.DigitsCharge code 4483 := by
  constructor
  all_goals first
    | (intro op w; rw [Indexed.replay_eq]; rfl)
    | (rw [Indexed.direct_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
