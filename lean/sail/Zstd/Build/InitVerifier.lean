import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Build.InitCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_build_init : Build.InitCode code ZstdPC.buildFse := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
