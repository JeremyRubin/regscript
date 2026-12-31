import RegScript.RV.Verifier.Indexed
import ZstdPC
import ZstdEmitCode
import Verifier

/-! Identify the resident literal emitter and both memory call targets
  from the release image used by the Sail fetch theorem. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_emit_entry : Emit.EntryCode code ZstdPC.emit := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_emit_transfer : Emit.TransferCode code ZstdPC.emit := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

theorem zstd_emit_return : Emit.ReturnCode code ZstdPC.emit := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
