import VerifierFetch
import Zstd.Huffman.InlineCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Emit.Inline

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_inline_chunk : ChunkCode code 6833 := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem zstd_inline_debit : DebitCode code 6833 := by
  exact ⟨fun _ _ => rfl,
    fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
