import VerifierFetch
import Zstd.Huffman.FseCallCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_weight_fse_call : Block.WeightFseCode code 6833 9011 := by
  constructor
  · intro op t; rfl
  decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
