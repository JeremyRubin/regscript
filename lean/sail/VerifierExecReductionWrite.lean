import RegScript.RV.Verifier.Indexed
import Verifier
import ExecReductionWriteCode

/-! Bind the packed reduction's fixed-width serialization to rs_base_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem reduction_write_code : BaseOp.ReductionWrite code 4178 := by
  constructor <;> rw [Indexed.replay_eq] <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
