import VerifierFetch
import Zstd.Sequence.ExtraCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_sequence_extra : Block.ExtraCode code 6833 := by
  constructor <;> intro op u <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
