import VerifierLeaf
import SourceTables

/-! Check all three source tables in the linked data. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem source_data : SourceOp.Data rodata := by
  constructor <;> decide +kernel

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
