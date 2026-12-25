import ExecDigitsRead
import VerifierExecPolicy

/-! Bind the two DIGITS byte reads and selector call to the linked release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem digits_read_code : BaseOp.DigitsRead code 5192 3216 4268 := by
  exact ⟨⟨fun _ _ => rfl, by decide +kernel⟩, fun _ => rfl,
    ⟨fun _ _ => rfl, by decide +kernel⟩, fun _ => rfl,
    fun _ _ => rfl, by decide +kernel, by decide, fun _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
