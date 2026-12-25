import ExecJoinCode
import VerifierExecPolicy

/-! Bind both JOIN loops, their call sites, and the failure paths. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem copy_call : Replay.callTarget code (5192+444) = some (address 49152) := by
  decide +kernel

theorem join_code : BaseOp.Join.Code code 5192 := by
  exact ⟨fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    copy_call, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
