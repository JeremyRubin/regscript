import ExecReductionReadCode
import VerifierExecPolicy

/-! Check the packed SUM_ABS operand calls and jump-table dispatch
  against the linked base switch. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem reduction_read : BaseOp.ReductionRead code 5192 3216 4268 := by
  exact ⟨fun _ => rfl, ⟨fun _ _ => rfl, by decide +kernel⟩, fun _ => rfl,
    ⟨fun _ _ => rfl, by decide +kernel⟩, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, by decide +kernel, by decide, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem reduction_table {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : BaseOp.ReductionTable domain m 5192 :=
  BaseOp.ReductionTable.ofData rom (by decide +kernel) (by decide +kernel)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
