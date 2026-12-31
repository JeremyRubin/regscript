import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Paged.LiteralVisitCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged.Literal

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_paged_literal_dispatch : DispatchCode code ZstdPC.emit := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_paged_literal_advance : AdvanceCode code ZstdPC.emit := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
