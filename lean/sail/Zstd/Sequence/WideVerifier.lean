import VerifierFetch
import Zstd.Sequence.WideCode

/-! Bind the eight-byte path of look to the linked compressed_block. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_sequence_wide : Block.WideCode code 6833 := by
  constructor <;> intro op u <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
