import RegScript.RV.Verifier.Indexed
import ExecProductMulCode
import VerifierLeaf

/-! Bind the common multiply-and-carry block of the two packed
  product operations to the linked release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem product_mul_code : ProductOp.ProductCode code 5333 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
