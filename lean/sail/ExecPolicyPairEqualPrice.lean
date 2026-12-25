import ExecPolicyPairEqualCode
import WalkHeaderDebitCode

/-! The first comparison selects the length to charge. It can skip
  the instruction copying the second length, so the two paths have
  different instruction counts but agree on the maximum. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel x y left : Nat} {work : Work}

private theorem EqualCode.select (code : EqualCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+488) w m)
    (active : Active domain v w pc m)
    (first : readLE m 8 (base v+24) = x) (second : readLE m 8 (base v+568) = y) :
    ∃ n, Link.AtPC text domain s n (policy+493) (equalSizes w x y (max x y)) m := by
  have := active.stack.top
  have := active.stack.fits 2
  have smallX : x < 2^64 := first ▸ read_fits m 8 (base v+24)
  have smallY : y < 2^64 := second ▸ read_fits m 8 (base v+568)
  have peek : Link.AtPC text domain s (fuel+4) (if y < x then policy+493 else policy+492)
      (equalSizes w x y x) m := by
    apply hit.then_segment image (by decide)
    rw [code.sizes, active.sp,
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 568 = base v+568 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) first ?_
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) second ?_
    dsimp only
    rw [show rv.plus x 0 = x from Nat.mod_eq_of_lt smallX]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases larger : y < x
  · rw [if_pos larger] at peek
    rw [Nat.max_eq_left (Nat.le_of_lt larger)]
    exact ⟨_, peek⟩
  rw [if_neg larger] at peek
  have copy := peek.then_tail image (by decide) (code.right rv _)
  rw [show equalSizes w x y x 10 = y from rfl, show rv.plus y 0 = y from Nat.mod_eq_of_lt smallY] at copy
  have overwrite : put (equalSizes w x y x) 13 y = equalSizes w x y y := by
    funext i
    by_cases h : i = 13 <;> simp [equalSizes, put, h]
  rw [overwrite] at copy
  rw [Nat.max_eq_right (Nat.le_of_not_lt larger)]
  exact ⟨_, copy⟩

theorem equalPriced.price (limit : max x y ≤ 520) :
    equalPriced rv (equalSizes w x y (max x y)) left 13 = VM.units (max x y) := by
  change rv.right (rv.plus (max x y) 7) 3 = _
  rw [show rv.plus (max x y) 7 = max x y+7 from Nat.mod_eq_of_lt (by omega)]
  exact Nat.shiftRight_eq_div_pow _ _

theorem EqualCode.balance (code : EqualCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+488) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (first : readLE m 8 (base v+24) = x) (second : readLE m 8 (base v+568) = y)
    (limit : max x y ≤ 520) :
    ∃ n, Link.AtPC text domain s n
      (if work.remaining.toNat < VM.units (max x y) then policy+987 else policy+497)
      (equalPriced rv (equalSizes w x y (max x y)) work.remaining.toNat) m := by
  obtain ⟨n, ready⟩ := code.select image hit active first second
  have := data.room
  refine ⟨n+4, ready.then_segment image (by decide) ?_⟩
  rw [code.cost, show equalSizes w x y (max x y) 8 = v 10 from active.machine,
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
  dsimp only
  rw [equalPriced.price limit]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem EqualCode.pay (code : EqualCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+497) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (first : w 12 = x) (second : w 10 = y) (balance : w 11 = work.remaining.toNat)
    (amount : w 13 = VM.units (max x y)) (limit : max x y ≤ 520)
    (enough : VM.units (max x y) ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+6) (if x ≠ y then policy+958 else policy+503)
      (equalPaid rv w work.spent.toNat) (receipt v m (bodyCost work (VM.units (max x y)))) := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.debit, active.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.spent ?_
  have fields (op : Alu) :
      equalPaid op w work.spent.toNat 13 = op.plus (op.signed 32 work.spent.toNat) (w 13) ∧
      equalPaid op w work.spent.toNat 11 = op.subWord (w 11) (w 13) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, first, second, balance, amount]
  have small : VM.units (max x y) ≤ 319 := by unfold VM.units; omega
  refine Link.Reaches.store (Preflight.paidRegs.spent work.spent small)
    (.store (sub_units work.remaining enough) ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
