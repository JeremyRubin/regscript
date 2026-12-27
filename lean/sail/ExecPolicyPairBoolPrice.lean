import ExecPolicyPairBoolCode

/-! Resolve the rounded byte charge and both 32-bit receipt stores.
  The two operand lengths together fit two maximum-sized cells. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel x y p left : Nat} {work : Work}

theorem boolPriced.price (limit : x+y ≤ 2*520) :
    boolPriced rv w x y left 13 = VM.units (x+y) := by
  change rv.right (rv.plus (rv.plus x y) 7) 3 = _
  rw [show rv.plus x y = x+y from Nat.mod_eq_of_lt (by omega),
    show rv.plus (x+y) 7 = x+y+7 from Nat.mod_eq_of_lt (by omega)]
  exact Nat.shiftRight_eq_div_pow _ _

theorem BoolCode.balance (code : BoolCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+118) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (first : readLE m 8 (base v+24) = x) (second : readLE m 8 (base v+568) = y)
    (limit : x+y ≤ 2*520) :
    Link.AtPC text domain s (fuel+7)
      (if work.remaining.toNat < VM.units (x+y) then policy+854 else policy+125)
      (boolPriced rv w x y work.remaining.toNat) m := by
  have := active.stack.top
  have := active.stack.fits 2
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.cost, active.sp, active.machine,
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 568 = base v+568 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) first ?_
  refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) second ?_
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
  dsimp only
  rw [boolPriced.price limit]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem BoolCode.pay (code : BoolCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+125) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (ptr : readLE m 8 (base v+16) = p) (balance : w 12 = work.remaining.toNat)
    (amount : w 13 = VM.units (x+y)) (limit : x+y ≤ 2*520)
    (enough : VM.units (x+y) ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+8) (if v 12 = 8 then policy+133 else policy+732)
      (boolPaid rv w work.spent.toNat p)
      (receipt v m (bodyCost work (VM.units (x+y)))) := by
  have := active.stack.top
  have := active.stack.fits 2
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.debit, active.machine, active.sp,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.spent ?_
  refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) ptr ?_
  have fields (op : Alu) :
      boolPaid op w work.spent.toNat p 13 = op.plus (op.signed 32 work.spent.toNat) (w 13) ∧
      boolPaid op w work.spent.toNat p 15 = op.subWord (w 12) (w 13) ∧
      boolPaid op w work.spent.toNat p 14 = op.plus 0 8 := ⟨rfl, rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2.1, (fields rv).2.2, show rv.plus 0 8 = 8 from rfl,
    active.kind, balance, amount]
  simp only [ne_eq, ite_not]
  have small : VM.units (x+y) ≤ 319 := by unfold VM.units; omega
  refine Link.Reaches.store (PolicyOp.addPrice work.spent (by omega))
    (.store (sub_units work.remaining enough) ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
