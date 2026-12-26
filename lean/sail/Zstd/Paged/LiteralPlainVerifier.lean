import VerifierFetch
import Zstd.Paged.LiteralPlainCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged.Literal

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_paged_literal_plain : PlainCode code 8319 := by
  exact ⟨fun _ _ => rfl,
    by decide +kernel,
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ _ => rfl,
    by decide +kernel,
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
