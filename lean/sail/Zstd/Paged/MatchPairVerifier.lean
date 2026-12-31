import RegScript.RV.Verifier.Indexed
import Zstd.Paged.MatchPairLaneVerifier

namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open Verifier

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem pairCode : PairCode code ZstdPC.copy := by
  refine ⟨?_,?_,?_,?_,?_,?_,pairStart,?_,pairNext,?_,?_⟩
  all_goals first
    | (intro op w; rw [Indexed.replay_eq]; rfl)
    | (intro l; cases l <;> rw [Indexed.direct_eq] <;> rfl)
    | (rw [Indexed.direct_eq]; rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
