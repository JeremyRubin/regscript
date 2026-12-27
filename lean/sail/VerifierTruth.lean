import VerifierTruthCode
import VerifierSource
import VerifierSourceData
import WalkTruthHandler

/-! Bind the execution-only IF logic to the source reader. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
theorem exec_if : WalkBatch.Conditional.Execution text walkStart baseSite.byte 2303 3281 :=
  ⟨walk_if, if_truth, source_code⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
