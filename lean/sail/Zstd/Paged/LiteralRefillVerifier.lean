import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Paged.LiteralRefillCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged.Literal

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_paged_literal_wide : WideCode code ZstdPC.emit := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_paged_literal_refill : RefillCode code ZstdPC.emit := by
  refine ⟨zstd_paged_literal_wide,?_,?_,?_,?_⟩ <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
