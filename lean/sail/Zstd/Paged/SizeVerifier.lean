import VerifierFetch
import Zstd.Paged.SizeCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_size : ZstdOp.Paged.SizeCode code 6442 6462 := by
  exact ⟨fun _ _ => rfl, by decide +kernel, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
