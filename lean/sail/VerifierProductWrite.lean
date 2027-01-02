import RegScript.RV.Verifier.Indexed
import ExecProductWriteCode
import VerifierLeaf

/-! Bind both packed product writes to rs_write_value in the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem product_write_code : ProductOp.WriteCode code 4982 3117 := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
