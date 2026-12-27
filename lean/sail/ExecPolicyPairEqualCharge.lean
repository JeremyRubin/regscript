import ExecPolicyPairEqualPrice
import WalkLoopCharge

/-! Insufficient work returns false without changing the receipt.
  Otherwise EQUAL enters its comparison with both original lengths. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel p q : Nat} {work : Work} {xs ys : Bytes}

theorem EqualCode.charge (code : EqualCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+340) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (first : Span domain v m 16 p xs) (second : Span domain v m 560 q ys)
    (limit : max xs.length ys.length ≤ 520) :
    let fee := VM.units (max xs.length ys.length)
    let a := receipt v m (bodyCost work fee)
    if work.remaining.toNat < fee then Answer text domain s v pc m false
    else ∃ n t, Active domain v t pc a ∧ t 12 = xs.length ∧ t 10 = ys.length ∧
      Link.AtPC text domain s n
        (if xs.length ≠ ys.length then policy+907 else policy+355) t a := by
  obtain ⟨_, next⟩ := code.balance image hit active data first.size second.size limit
  let sized := equalSizes w xs.length ys.length (max xs.length ys.length)
  let r := equalPriced rv sized work.remaining.toNat
  have held : Active domain v r pc m := by
    apply active.keep _ (fun _ _ _ => rfl)
    unfold r equalPriced sized equalSizes
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  dsimp only
  split
  · rename_i short
    rw [if_pos short] at next
    exact held.toFrame.abort layout image next
  rename_i enough
  rw [if_neg enough] at next
  have step := code.pay (x := xs.length) (y := ys.length) image next held data rfl rfl
    rfl (equalPriced.price limit) limit (Nat.le_of_not_lt enough)
  refine ⟨_, _, ?_, rfl, rfl, step⟩
  have := data.above
  apply held.keep _ (fun i lo hi => receipt_outside _ _ _ _ (by omega))
  unfold equalPaid
  iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
