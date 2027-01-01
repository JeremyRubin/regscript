import ExecVerifyEqualCompareCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Check the base verifier's VERIFY_EQUAL branch and the linked memcmp target. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem verify_equal_compare : BaseOp.EqualCompare code 4178 := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq] | decide +kernel
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
