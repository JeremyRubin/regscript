import VerifierFetch
import Zstd.Huffman.EmitWideVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_emit_refill : Emit.RefillCode code 8319 := by
  exact ⟨zstd_emit_wide,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
