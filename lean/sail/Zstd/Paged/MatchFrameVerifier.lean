import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Paged.MatchFrameCode

namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open Verifier
noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem frameCode : FrameCode code ZstdPC.copy := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
