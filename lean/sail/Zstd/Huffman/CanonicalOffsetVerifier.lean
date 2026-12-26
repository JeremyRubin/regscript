import VerifierFetch
import Zstd.Huffman.CanonicalCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_huffman_canonical_offset : Block.Canonical.OffsetCode code 6833 := by
  constructor <;> intro op t <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
