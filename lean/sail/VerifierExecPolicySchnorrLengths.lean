import ExecPolicySchnorrLengths
import VerifierFetch

/-! Bind the three operand length checks to the release policy. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_lengths : PolicyOp.Schnorr.LengthCode code 6361 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
