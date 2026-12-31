import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Paged.MatchGrowCode

namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open Verifier

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem growCode : GrowCode code ZstdPC.copy := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
