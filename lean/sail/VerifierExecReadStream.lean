import ExecReadStreamCode
import VerifierExecPolicy

/-! Bind the READ checks, stream take and span transfer to rs_base_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem read_stream_code : BaseOp.ReadStream code 5192 3198 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, by decide +kernel, fun _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
