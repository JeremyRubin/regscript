import ExecPolicySchnorrClaimCode
import VerifierFetch
import RegScript.RV.Verifier.Schnorr

/-! Bind the register verdict lookup and eight-byte comparison. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_claim : PolicyOp.Schnorr.ClaimCode code 4957 3367 := by
  exact ⟨fun _ _ => rfl, by decide +kernel, by decide, fun _ => rfl,
    Schnorr.register_width, fun _ _ => rfl, Schnorr.register_compare⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
