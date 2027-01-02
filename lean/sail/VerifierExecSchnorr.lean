import VerifierWalkPolicy
import WalkExecSchnorrCode

/-! Verify the compact BIP340SCHNORR reader installation and policy
call against the same walk image as scan-only mode. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_short_schnorr : WalkBatch.ShortSignature.Code code walkStart 5693 := by
  constructor
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
