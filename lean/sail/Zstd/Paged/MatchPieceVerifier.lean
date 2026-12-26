import VerifierFetch
import Zstd.Paged.MatchPieceCode

namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open Verifier

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem pieceCode : PieceCode code 8788 := by
  constructor <;> intro op w <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
