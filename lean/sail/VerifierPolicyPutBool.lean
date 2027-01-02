import ExecPolicyPutBoolCode
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Bind the packed Boolean stores and call target to the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_put_bool : PolicyOp.PutBool.Code code 6802 3320 := by
  refine ⟨?_, ?_, ?_, by decide, ?_⟩ <;> intros
  all_goals first | unfold Link.Epilogue; intros; simp only [Indexed.replay_eq]
                  | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
