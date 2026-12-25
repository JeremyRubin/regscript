import VerifierSource
import SourceRegisterCode

/-! Check the inlined read_cell paths in rs_source. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem source_registers : SourceOp.RegisterCode code 4268 := by
  constructor <;> intros <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
