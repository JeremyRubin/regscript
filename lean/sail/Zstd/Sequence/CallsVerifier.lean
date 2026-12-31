import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Sequence.CallsCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_table_calls : Block.CallsCode code ZstdPC.block ZstdPC.table := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
