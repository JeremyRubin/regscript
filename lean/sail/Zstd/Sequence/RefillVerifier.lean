import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Sequence.RefillCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_sequence_refill : Block.RefillCode code ZstdPC.block := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
