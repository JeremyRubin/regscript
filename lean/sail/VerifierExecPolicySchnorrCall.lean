import ExecPolicySchnorrCallCode
import RegScript.RV.Verifier.Indexed

/-! Bind the receipt stores and indirect call to the linked verifier. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_call : PolicyOp.Schnorr.CallCode code 5342 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
