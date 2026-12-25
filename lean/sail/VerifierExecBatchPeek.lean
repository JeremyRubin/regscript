import BatchPeekCode
import VerifierBatch

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem lookup : Batch.Peek.Lookup code 3331 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem lengths : Batch.Peek.Length code 3331 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem batch_peek : Batch.Peek.Code code batchId 3331 :=
  ⟨lookup, lengths, fun _ _ => rfl, rfl, by decide, fun _ _ => rfl, fun _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
