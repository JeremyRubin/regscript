import Zstd.Huffman.LastWeightDepthSpreadVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_huffman_last_depth : Block.LastWeight.LogCode code (6833+342) 16 17 17 := by
  refine ⟨zstd_huffman_last_depth_spread,?_,?_⟩ <;> intro op t <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
