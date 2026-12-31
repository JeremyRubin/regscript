import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Paged.SizeCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_size : ZstdOp.Paged.SizeCode code ZstdPC.size ZstdPC.readPrefix := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
