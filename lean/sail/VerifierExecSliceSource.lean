import ExecSliceSource
import VerifierExecPolicy

/-! Check the source ABI and direct call in the linked slice. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_source_code : SliceOp.SourceCode code 4964 4268 := by
  exact ⟨fun _ _ => rfl, by decide +kernel, by decide⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
