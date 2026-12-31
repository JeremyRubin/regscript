import ExecPolicyLoadCompactCode
import VerifierExecPolicy
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind the stream CompactSize call and its debit and word stores
  to the linked policy handler. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_load_compact_code : PolicyOp.LoadCompact.Code text 5333 2405 := by
  refine ⟨compact_leaf, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros; rw [← show code = loadLinked text 0 from rfl]
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
