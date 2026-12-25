import ExecPolicyByteChargeCode
import WalkHeaderDebitCode

/-! The two input lengths are each bounded by the cell size. The
  rounded sum therefore fits the fee register and both work counters. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel x y left : Nat} {work : Work}

theorem priced.price (right : w 10 = y) (limit : max x y ≤ 520) :
    priced rv w x left 13 = VM.units (x+y) := by
  change rv.right (rv.plus (rv.plus (w 10) x) 7) 3 = _
  rw [right, show rv.plus y x = y+x from Nat.mod_eq_of_lt (by omega), Nat.add_comm y x,
    show rv.plus (x+y) 7 = x+y+7 from Nat.mod_eq_of_lt (by omega)]
  exact Nat.shiftRight_eq_div_pow _ _

theorem ChargeCode.balance (code : ChargeCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+342) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (first : readLE m 8 (base v+568) = x) (right : w 10 = y) (limit : max x y ≤ 520) :
    Link.AtPC text domain s (fuel+6)
      (if work.remaining.toNat < VM.units (x+y) then policy+987 else policy+348)
      (priced rv w x work.remaining.toNat) m := by
  have := active.stack.top
  have := active.stack.fits 2
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.cost, active.sp, active.machine,
    show rv.plus (base v) 568 = base v+568 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) first ?_
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
  dsimp only
  rw [priced.price right limit]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem ChargeCode.pay (code : ChargeCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+348) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (balance : w 12 = work.remaining.toNat) (amount : w 13 = VM.units (x+y))
    (limit : max x y ≤ 520) (enough : VM.units (x+y) ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+5) (policy+353)
      (paid rv w work.spent.toNat) (receipt v m (bodyCost work (VM.units (x+y)))) := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.debit, active.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.spent ?_
  have fields (op : Alu) :
      paid op w work.spent.toNat 13 = op.plus (op.signed 32 work.spent.toNat) (w 13) ∧
      paid op w work.spent.toNat 12 = op.subWord (w 12) (w 13) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, balance, amount]
  have small : VM.units (x+y) ≤ 319 := by unfold VM.units; omega
  exact Link.Reaches.store (Preflight.paidRegs.spent work.spent small)
    (.store (sub_units work.remaining enough) (.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
