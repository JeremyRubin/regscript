import RegScript.RV.Verifier.Indexed
import ExecReductionReadCode
import Verifier

/-! Check the REDUCE operand calls and jump-table dispatch
  against the linked base switch. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem reduction_read : BaseOp.ReductionRead code 4483 2548 3595 := by
  constructor
  all_goals try apply BaseOp.ByteCall.mk
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) |
    (rw [Indexed.direct_eq]; rfl) | decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem reduction_table {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : BaseOp.ReductionTable domain m 4483 :=
  BaseOp.ReductionTable.ofData rom (by decide +kernel) (by decide +kernel)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
