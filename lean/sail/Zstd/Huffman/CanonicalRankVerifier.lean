import RegScript.RV.Verifier.Indexed
import Zstd.Huffman.CanonicalOffsetVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_huffman_canonical_rank : Block.Canonical.RankCode code ZstdPC.block := by
  refine ⟨zstd_huffman_canonical_offset,?_,?_⟩ <;> intro op t <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
