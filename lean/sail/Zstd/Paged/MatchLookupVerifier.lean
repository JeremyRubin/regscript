import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Paged.MatchLookupCode

namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open Verifier
noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem lookupCode : LookupCode code ZstdPC.copy := by
  constructor <;> intro l op w <;> cases l <;> rw [Indexed.replay_eq] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
