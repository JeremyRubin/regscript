import RegScript.RV.Verifier.Indexed
import Verifier
import ExecBaseEntry

/-! Bind the prologue, range check, signed loads, indirect jump
  and common epilogue of rs_base_op to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem base_op_layout : BaseOp.Layout code 4169 := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

theorem base_op_entry : BaseOp.Entry code 4169 := by
  refine ⟨base_op_layout, ?_, ?_⟩ <;> rw [Indexed.replay_eq] <;> intro op w <;> rfl

theorem base_op_table {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : BaseOp.Table domain m 4169 :=
  BaseOp.Table.ofData rom (by decide +kernel) (by decide +kernel)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
