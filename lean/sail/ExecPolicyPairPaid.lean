import ExecPolicyPairRun
import WalkLoopCharge

/-! Charging a pair preserves both borrowed operands, the frame
  descriptors and the packed-mode pointer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v : Registers} {m : RAM}
  {i offset : Nat} {xs : Bytes} {work : Work}

theorem Span.paid (span : Span domain v m offset i xs) (top : base v+624 = v 2)
    (above : v 2 ≤ v 10) (inside : offset+16 ≤ 576) (next : Work) :
    Span domain v (receipt v m next) offset i xs := by
  have clear := span.clear
  unfold SourceOp.MeterClear at clear
  refine ⟨(read_same _ _ ?_).trans span.pointer, (read_same _ _ ?_).trans span.size,
    span.value.keep ?_, span.clear⟩
  all_goals intros; exact receipt_outside _ _ _ _ (by omega)

theorem machinePaid (data : VerifyMachine domain v m work) (next : Work) :
    VerifyMachine domain v (receipt v m next) next := by
  refine ⟨data.above, data.room, data.mapped, ?_, ?_, ?_⟩
  · rw [read_same 8 (v 10+352) (fun k lo hi => receipt_outside v m next k (by omega))]
    exact data.packed
  · unfold receipt
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ 4 _ _ next.spent.toNat_lt
  unfold receipt
  exact read_store _ 4 _ _ next.remaining.toNat_lt

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
