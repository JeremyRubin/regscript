import ExecJoinBitsReadCode
import VerifierExecPolicy

/-! Check the second JOIN_BITS operand call, the length tests and
  both trailing byte reads against the linked release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem join_bits_read : BaseOp.JoinRead code 5192 3216 4423 := by
  exact ⟨fun _ => rfl, fun _ _ => rfl, by decide +kernel, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, ⟨fun _ _ => rfl, by decide +kernel⟩,
    fun _ => rfl, ⟨fun _ _ => rfl, by decide +kernel⟩, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
