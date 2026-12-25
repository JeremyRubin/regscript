import ExecProductWriteCode
import VerifierExecPolicy

/-! Bind both packed product writes to rs_write_value in the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem product_write_code : ProductOp.WriteCode code 6065 4027 := by
  exact ⟨fun _ _ => rfl, by decide +kernel, fun _ => rfl,
    fun _ _ => rfl, by decide +kernel, fun _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
