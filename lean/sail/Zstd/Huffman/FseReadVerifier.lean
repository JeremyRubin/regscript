import VerifierFetch
import Zstd.Huffman.FseReadCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_weight_read : Block.WeightReadCode code 6833 := by
  constructor <;> intro op v <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
