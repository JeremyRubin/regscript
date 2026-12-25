import VerifierBatch
import BatchInvokeRun

/-! The inlined `call_deque_routine` in the packed release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_invoke_code : Batch.InvokeCode code batchId := by
  constructor <;> intro op w <;> rfl

theorem batch_invoke : Batch.Invoke text batchId :=
  ⟨verifier_image, batch_layout, batch_pop, batch_order, batch_invoke_code⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
