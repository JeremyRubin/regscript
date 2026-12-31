import RegScript.RV.Verifier.Indexed
import Verifier
import Zstd.Paged.DecodeCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

theorem zstd_paged_calls : ZstdOp.Paged.Decode.CallsCode code ZstdPC.decode := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
