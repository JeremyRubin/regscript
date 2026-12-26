import ExecPolicySchnorrReturn
import VerifierFetch

/-! Bind the callback status branch and the output load to the
  release instructions that lead to the common Boolean writer. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_return : PolicyOp.Schnorr.ReturnCode code 4778 :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
