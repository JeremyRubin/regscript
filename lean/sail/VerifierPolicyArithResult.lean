import ExecPolicyArithResultStores
import ExecPolicyArithResultDispatch
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Check the secondary policy dispatch and the four expression
  results against the released text. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem policy_arith_result : PolicyOp.Arith.ResultCode code 5342 := by
  constructor
  · constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl
  case size => intro wide op w; cases wide <;> simp only [Indexed.replay_eq] <;> rfl
  all_goals intros; simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
