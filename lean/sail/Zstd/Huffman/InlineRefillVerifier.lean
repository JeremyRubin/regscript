import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Huffman.InlineRefillCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Emit.Inline

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_inline_wide : WideCode code ZstdPC.block := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_inline_refill : RefillCode code ZstdPC.block := by
  refine ⟨zstd_inline_wide,?_,?_,?_,?_⟩ <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
