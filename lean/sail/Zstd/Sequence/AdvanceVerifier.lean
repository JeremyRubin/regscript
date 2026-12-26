import VerifierFetch
import Zstd.Sequence.AdvanceCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_sequence_advance : Block.AdvanceCode code 6833 8769 := by
  constructor
  all_goals first | intro op w; rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
