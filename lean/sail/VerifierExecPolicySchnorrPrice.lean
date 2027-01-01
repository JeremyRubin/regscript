import ExecPolicySchnorrPriceCode
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Bind the pricing arithmetic and both budget tests to rs_policy_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_price : PolicyOp.SchnorrPrice.Code code 5342 := by
  constructor
  case balance => intro one op w; cases one <;> simp only [Indexed.replay_eq] <;> rfl
  all_goals intros; simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
