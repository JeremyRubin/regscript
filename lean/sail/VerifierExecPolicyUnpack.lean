import ExecPolicyUnpackCode
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Check both unsigned byte orders, the signed round trip and
  the debit and write_word call against the linked policy code. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem policy_unpack_code : PolicyOp.Unpack.Code code 5333 6470 6521 5309 := by
  constructor
  · intro w; simp only [Indexed.replay_eq] <;> rfl
  · constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl
  all_goals constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
