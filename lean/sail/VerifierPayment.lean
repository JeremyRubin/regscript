import VerifierInvoke
import BatchPaymentCode

/-! Inlined argument pricing and transfer to rs_write_value. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_payment : Batch.Payment code batchId 4027 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
