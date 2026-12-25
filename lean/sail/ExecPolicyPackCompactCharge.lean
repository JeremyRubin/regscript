import ExecPolicyPackCompactCode
import WalkLoopCharge

/-! PACKCOMPACT charges the rounded output size after serialization.
  A failed debit preserves the caller's work counters. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy fuel p n k : Nat} {work : Work} {xs : Bytes}

private theorem Code.debit (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+996) w m) (live : Active domain v w pc m)
    (data : VerifyMachine domain v m work) (amount : w 11 = VM.units n)
    (balance : w 10 = work.remaining.toNat) (width : n ≤ 9)
    (paid : VM.units n ≤ work.remaining.toNat) :
    let z := receipt v m (bodyCost work (VM.units n))
    ∃ t, Active domain v t pc z ∧ t 12 = base v+560 ∧ t 13 = w 13 ∧
      Link.AtPC text domain s (fuel+7) (policy+839) t z := by
  have := data.room
  have := data.above
  have := live.stack.top
  let u := compactPaid rv w work.spent.toNat
  let t := put u 12 (rv.plus (w 2) 560)
  refine ⟨t, ?_, ?_, rfl, ?_⟩
  · apply live.keep _ (fun i _ hi => receipt_outside _ _ _ _ (by omega))
    unfold t u compactPaid
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  · change rv.plus (w 2) 560 = _
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have fields (op : Alu) : compactPaid op w work.spent.toNat 11 =
      op.plus (op.signed 32 work.spent.toNat) (w 11) ∧
      compactPaid op w work.spent.toNat 10 = op.subWord (w 10) (w 11) := ⟨rfl, rfl⟩
  apply hit.then_segment image (by decide)
  rw [code.pay, live.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
  dsimp only
  rw [(fields rv).1, (fields rv).2, amount, balance]
  have small : VM.units n ≤ 32 := by unfold VM.units; omega
  exact Link.Reaches.store (add_units work.spent small)
    (.store (sub_units work.remaining paid) (.tail _ _ _ _))

theorem Code.charge (code : Code (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+983) w m) (live : Active domain v w pc m)
    (data : VerifyMachine domain v m work) (size : w 13 = xs.length)
    (value : SourceOp.Borrow domain m (base v+560) xs) (small : xs.length ≤ 9) :
    if work.remaining.toNat < VM.units xs.length then Answer text domain s v pc m false
    else
      let z := receipt v m (bodyCost work (VM.units xs.length))
      ∃ k u, Active domain v u pc z ∧ u 12 = base v+560 ∧ u 13 = xs.length ∧
        SourceOp.Borrow domain z (base v+560) xs ∧ Link.AtPC text domain s k (policy+839) u z := by
  have := data.room
  have := data.above
  have := live.stack.top
  let u := compactPrice rv w work.remaining.toNat
  have amount : u 11 = VM.units xs.length := by
    change rv.right (rv.plus (w 13) 7) 3 = _
    rw [size, show rv.plus xs.length 7 = xs.length+7 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.shiftRight_eq_div_pow _ _
  have check : Link.AtPC text domain s (fuel+4)
      (if work.remaining.toNat ≥ VM.units xs.length then policy+996 else policy+987) u m := by
    apply hit.then_segment image (by decide)
    rw [code.price, live.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
    dsimp only
    unfold u at amount
    rw [amount]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Active domain v u pc m := by
    apply live.keep _ fun _ _ _ => rfl
    unfold u compactPrice
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  split
  · rename_i short
    rw [if_neg (by omega)] at check
    exact held.toFrame.abort layout image check
  rename_i enough
  rw [if_pos (by omega)] at check
  obtain ⟨t, active, ptr, len, back⟩ :=
    code.debit image check held data amount rfl small (by omega)
  exact ⟨_, t, active, ptr, len.trans size,
    value.keep (fun i lo hi => receipt_outside _ _ _ _ (by omega)), back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
