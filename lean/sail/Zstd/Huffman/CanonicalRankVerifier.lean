import Zstd.Huffman.CanonicalOffsetVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_huffman_canonical_rank : Block.Canonical.RankCode code 6833 := by
  refine ⟨zstd_huffman_canonical_offset,?_,?_⟩ <;> intro op t <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
