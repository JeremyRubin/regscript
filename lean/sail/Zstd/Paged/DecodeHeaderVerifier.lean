import RegScript.RV.Verifier.Indexed
import Verifier
import Zstd.Paged.DecodeCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

theorem zstd_paged_header : ZstdOp.Paged.Decode.HeaderCode code ZstdPC.decode := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
