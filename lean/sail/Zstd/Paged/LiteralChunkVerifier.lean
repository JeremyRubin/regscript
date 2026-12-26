import VerifierFetch
import Zstd.Paged.LiteralCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged.Literal

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_paged_literal_chunk : ChunkCode code 8319 := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem zstd_paged_literal_debit : DebitCode code 8319 := by
  exact ⟨fun _ _ => rfl,
    fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
