import VerifierFetch
import Zstd.Huffman.WeightCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_weights : Block.WeightCode code 6833 := by
  constructor <;> intro op u <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
