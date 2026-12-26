import VerifierFetch
import Zstd.Huffman.NibblesCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_huffman_nibbles : Block.Nibbles.Code code 6833 := by
  constructor <;> intro op t <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
