import VerifierFetch
import ZstdSequenceCode

/-! Link the nonempty sequence header and the first table transfer to
  the same release image used for the literal and return proofs. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_block_count : Block.CountCode code 8813 10677 := by
  constructor
  all_goals first | intro op w; rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
