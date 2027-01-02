import ExecPolicyPackReadCode
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Bind both conversion branches to the release operand and byte calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem policy_pack_read : PolicyOp.Pack.ReadCode code 5693 3764 2548 := by
  constructor
  · constructor <;> intros
    all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq] | decide +kernel
    all_goals rfl
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
