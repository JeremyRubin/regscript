import ExecPolicyLoadCompactCode
import VerifierExecPolicy
import VerifierLeaf

/-! Bind the stream CompactSize call and its debit and word stores
  to the linked policy handler. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_load_compact_code : PolicyOp.LoadCompact.Code text 6361 3285 := by
  refine ⟨compact_leaf, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
