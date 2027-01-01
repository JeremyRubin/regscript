import RegScript.RV.Verifier.Indexed
import VerifierLeaf
import BatchWriteRoute

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_register : Batch.RegisterPath code 3117 3129 := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
