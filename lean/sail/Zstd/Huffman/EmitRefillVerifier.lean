import RegScript.RV.Verifier.Indexed
import Verifier
import Zstd.Huffman.EmitWideVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_emit_refill : Emit.RefillCode code ZstdPC.emit := by
  refine ⟨zstd_emit_wide,?_,?_,?_,?_⟩ <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
