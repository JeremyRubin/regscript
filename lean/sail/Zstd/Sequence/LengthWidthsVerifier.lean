import VerifierFetch
import Zstd.Sequence.LengthWidthsCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_sequence_length_widths : Block.LengthWidthsCode code 6833 := by
  intro op w
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
