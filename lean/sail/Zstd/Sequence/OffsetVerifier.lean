import VerifierFetch
import Zstd.Sequence.OffsetCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_sequence_offset : Block.OffsetCode code 6833 := by
  intro op w
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
