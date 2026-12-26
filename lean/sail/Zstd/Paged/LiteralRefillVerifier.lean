import VerifierFetch
import Zstd.Paged.LiteralRefillCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged.Literal

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_paged_literal_wide : WideCode code 8319 := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem zstd_paged_literal_refill : RefillCode code 8319 := by
  exact ⟨zstd_paged_literal_wide,
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
