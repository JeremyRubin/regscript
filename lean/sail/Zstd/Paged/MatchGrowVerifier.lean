import VerifierFetch
import Zstd.Paged.MatchGrowCode

namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open Verifier

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem growCode : GrowCode code 8788 := by
  constructor <;> first | rfl | intro op w; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
