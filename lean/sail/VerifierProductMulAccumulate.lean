import RegScript.RV.Verifier.Indexed
import ExecProductMulAccumulate
import VerifierLeaf

/-! Check the two additions and both carry tests against the
  packed product handler in the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem product_accumulate_code : ProductOp.AccumulateCode code 4973 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
