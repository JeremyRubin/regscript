import RegScript.RV.Verifier.Indexed
import ZstdPC
import Zstd.Paged.AdvanceCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_literal_advance : AdvanceCode code (ZstdPC.emit+206) (ZstdPC.emit+30) 19 20 := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_match_advance : AdvanceCode code (ZstdPC.copy+194) (ZstdPC.copy+29) 18 8 := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
