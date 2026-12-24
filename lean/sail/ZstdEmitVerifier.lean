import ZstdEmitCode
import VerifierFetch

/-! Identify the resident literal emitter and both host call targets
  from the release image used by the Sail fetch theorem. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_emit_entry : Emit.EntryCode code 10300 := by
  constructor <;> intro op w <;> rfl

theorem zstd_emit_transfer : Emit.TransferCode code 10300 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, by decide +kernel, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, by decide +kernel⟩

theorem zstd_emit_return : Emit.ReturnCode code 10300 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
