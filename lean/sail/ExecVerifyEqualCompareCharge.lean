import ExecVerifyEqualCompareCode
import ExecPolicyPairEqualPrice
import ExecDigitsChargeCheck

/-! Charge the rounded maximum byte length once. The length mismatch
  path therefore pays even though it never needs to read either span. -/
namespace RegScript.RV64.SailProof.BaseOp.EqualCompare

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge PolicyOp.Pair

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel byte x y : Nat} {work : Work}

private theorem select (code : EqualCompare (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+465) w m)
    (active : EqualActive domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (left : readLE m 8 (base v+544) = x) (right : readLE m 8 (base v+24) = y)
    (limit : max x y ≤ 520) :
    ∃ n, Link.AtPC text domain s n (start+470) (equalSizes w x y (max x y)) m := by
  have := active.stack.top
  have := active.stack.fits 2
  have peek : Link.AtPC text domain s (fuel+4) (if y < x then start+470 else start+469)
      (equalSizes w x y x) m := by
    apply hit.then_segment image (by decide)
    rw [code.sizes, active.sp,
      show rv.plus (base v) 544 = base v+544 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) left ?_
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) right ?_
    dsimp only
    rw [show rv.plus x 0 = x from Nat.mod_eq_of_lt (by omega)]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases larger : y < x
  · rw [if_pos larger] at peek
    rw [Nat.max_eq_left (Nat.le_of_lt larger)]
    exact ⟨_, peek⟩
  rw [if_neg larger] at peek
  have copy := peek.then_tail image (by decide) (code.right rv _)
  rw [show equalSizes w x y x 10 = y from rfl, show rv.plus y 0 = y from
    Nat.mod_eq_of_lt (by omega)] at copy
  have overwrite : put (equalSizes w x y x) 13 y = equalSizes w x y y := by
    funext i
    by_cases h : i = 13 <;> simp [equalSizes, put, h]
  rw [overwrite] at copy
  rw [Nat.max_eq_right (Nat.le_of_not_lt larger)]
  exact ⟨_, copy⟩

private theorem debitStep (code : EqualCompare (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+474) w m)
    (machine : w 8 = v 10) (data : PolicyOp.VerifyMachine domain v m work)
    (first : w 12 = x) (second : w 10 = y) (balance : w 11 = work.remaining.toNat)
    (amount : w 13 = VM.units (max x y)) (limit : max x y ≤ 520)
    (enough : VM.units (max x y) ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+6) (if x ≠ y then start+825 else start+480)
      (equalPaid rv w work.spent.toNat) (receipt v m (bodyCost work (VM.units (max x y)))) := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.debit, machine,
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

theorem charge (code : EqualCompare (loadLinked text 0) start)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+465) w m)
    (active : EqualActive domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (data : PolicyOp.VerifyMachine domain v m work) (left : readLE m 8 (base v+544) = x)
    (right : readLE m 8 (base v+24) = y) (limit : max x y ≤ 520) :
    let fee := VM.units (max x y)
    let a := receipt v m (bodyCost work fee)
    if work.remaining.toNat < fee then PolicyOp.Answer text domain s v pc m false
    else ∃ n t, Frame domain v t pc a ∧ t 12 = x ∧
      Link.AtPC text domain s n (if x ≠ y then start+825 else start+480) t a := by
  obtain ⟨n, ready⟩ := code.select image hit active mapped left right limit
  let t := equalPriced rv (equalSizes w x y (max x y)) work.remaining.toNat
  have := data.room
  have next : Link.AtPC text domain s (n+4)
      (if work.remaining.toNat < VM.units (max x y) then start+825 else start+474) t m := by
    apply ready.then_segment image (by decide)
    rw [code.cost, show equalSizes w x y (max x y) 8 = v 10 from active.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
    dsimp only
    rw [equalPriced.price limit]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Frame domain v t pc m := by
    unfold t equalPriced equalSizes
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  dsimp only
  split
  · rename_i short
    rw [if_pos short] at next
    exact DigitsCharge.reject byteCode layout image next held
  rename_i enough
  rw [if_neg enough] at next
  have step := code.debitStep (x := x) (y := y) image next active.machine data rfl rfl rfl
    (equalPriced.price limit) limit (Nat.le_of_not_lt enough)
  refine ⟨_, _, ?_, rfl, step⟩
  have := data.above
  apply held.keep _ (fun i lo hi => receipt_outside _ _ _ _ (by omega))
  unfold equalPaid
  iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.EqualCompare
