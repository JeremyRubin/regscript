import RegScript.RV.Verifier.Indexed
import ExecDigitsWrite
import VerifierLeaf

/-! Bind the DIGITS writer call and return to the linked verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem digits_write_code : BaseOp.DigitsWrite code 4483 3320 := by
  constructor
  all_goals first
    | (intro op w; rw [Indexed.replay_eq]; rfl)
    | (rw [Indexed.direct_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
