import VerifierFetch
import Zstd.Paged.EntryCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_plan : ZstdOp.Paged.PlanCode code 6781 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by decide +kernel,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by decide +kernel, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
