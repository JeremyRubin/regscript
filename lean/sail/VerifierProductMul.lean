import ExecProductMulCode
import VerifierExecPolicy

/-! Bind the common multiply-and-carry block of the two packed
  product operations to the linked release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem product_mul_code : ProductOp.ProductCode code 6065 := by
  exact ⟨fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
