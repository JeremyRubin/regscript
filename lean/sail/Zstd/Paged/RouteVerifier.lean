import RegScript.RV.Verifier.Indexed
import Verifier
import Zstd.Paged.RouteCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_paged_route : Route.Code code ZstdPC.block := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
