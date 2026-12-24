import PolicyConstLength
import WalkHeaderDebitCode

/-! Charge one unit per eight literal bytes. No receipt write is
  reached for an insufficient budget. -/
namespace RegScript.RV64.SailProof.PolicyOp.Const

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy compact take operand writer fuel n : Nat} {work : Work}

private theorem price {left : Nat} (size : w 11 = n) (limit : n ≤ 520) :
    priced rv w left 12 = VM.units n := by
  change rv.right (rv.plus (w 11) 7) 3 = _
  rw [size, show rv.plus n 7 = n+7 from Nat.mod_eq_of_lt (by omega)]
  exact Nat.shiftRight_eq_div_pow _ _

theorem Code.balance (code : Code (loadLinked text 0) policy compact take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+206) w m)
    (active : Active domain v w pc m) (size : w 11 = n) (limit : n ≤ 520)
    (data : VerifyMachine domain v m work) :
    Link.AtPC text domain s (fuel+4)
      (if work.remaining.toNat < VM.units n then policy+987 else policy+210)
      (priced rv w work.remaining.toNat) m := by
  have := data.room
  have value : priced rv w work.remaining.toNat 12 = VM.units n := price size limit
  apply hit.then_segment image (by decide)
  rw [code.cost, active.machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
  dsimp only
  rw [value]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.pay (code : Code (loadLinked text 0) policy compact take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+210) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (balance : w 10 = work.remaining.toNat) (amount : w 12 = VM.units n)
    (limit : n ≤ 520) (enough : VM.units n ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+5) (policy+215)
      (paid rv w work.spent.toNat) (receipt v m (bodyCost work (VM.units n))) := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.debit, active.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.spent ?_
  have fields (op : Alu) :
      paid op w work.spent.toNat 12 = op.plus (op.signed 32 work.spent.toNat) (w 12) ∧
      paid op w work.spent.toNat 10 = op.subWord (w 10) (w 12) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, balance, amount]
  exact Link.Reaches.store (Preflight.paidRegs.spent work.spent (by unfold VM.units; omega))
    (.store (sub_units work.remaining enough) (.tail _ _ _ _))

private theorem pricedActive (h : Active domain v w pc m) (op : Alu) (left : Nat) :
    Active domain v (priced op w left) pc m := by
  refine ⟨?_, h.machine, h.dest, h.kind, h.reader⟩
  unfold priced
  iterate 3 refine Frame.put ?_ _ _ (by decide)
  exact h.toFrame

private theorem paidActive (h : Active domain v w pc m) (data : VerifyMachine domain v m work) :
    Active domain v (paid rv w work.spent.toNat) pc (receipt v m (bodyCost work (VM.units n))) := by
  have kept : Preserved w (paid rv w work.spent.toNat) := by
    unfold paid
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have := data.above
  exact ⟨h.keep kept (fun i lo hi => receipt_outside _ _ _ _ (by omega)),
    h.machine, h.dest, h.kind, h.reader⟩

theorem Code.charge (code : Code (loadLinked text 0) policy compact take)
    (handler : Move.Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+206) w m)
    (active : Active domain v w pc m) (size : w 11 = n) (limit : n ≤ 520)
    (data : VerifyMachine domain v m work) :
    if work.remaining.toNat < VM.units n then Answer text domain s v pc m false
    else
      let a := receipt v m (bodyCost work (VM.units n))
      ∃ t, Active domain v t pc a ∧ t 11 = n ∧
        Link.AtPC text domain s (fuel+9) (policy+215) t a := by
  have balance := code.balance image hit active size limit data
  let t := priced rv w work.remaining.toNat
  have frame := pricedActive active rv work.remaining.toNat
  split
  · rename_i short
    rw [if_pos short] at balance
    exact handler.abort layout image balance frame.toFrame
  rename_i funded
  rw [if_neg funded] at balance
  have units : t 12 = VM.units n := price size limit
  have next := code.pay image balance frame data rfl units limit (Nat.le_of_not_lt funded)
  exact ⟨_, paidActive frame data, size, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Const
