import RegScript.RV.Verifier.Indexed
import Verifier
import Zstd.Paged.EntryCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_visit : ZstdOp.Paged.VisitCode code ZstdPC.paged := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
