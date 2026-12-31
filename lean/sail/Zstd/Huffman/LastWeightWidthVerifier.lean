import RegScript.RV.Verifier.Indexed
import Zstd.Huffman.LastWeightWidthSpreadVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_huffman_last_width : Block.LastWeight.LogCode code (ZstdPC.block+551) 5 6 5 := by
  refine ⟨zstd_huffman_last_width_spread,?_,?_⟩ <;> intro op t <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
