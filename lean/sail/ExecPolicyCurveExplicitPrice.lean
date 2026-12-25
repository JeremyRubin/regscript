import ExecPolicyCurveExplicitCode
import WalkLoopCharge

/-! The charge is four times the square of the rounded field width,
  plus the rounded descriptor size including its width byte. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc policy take fuel p len table target user : Nat}
  {work : Work} {width : UInt8} {fields rest : Bytes}

def explicitFee (width : Nat) := VM.units (1+6*width) + 4*(VM.units width)^2

private def cost (op : Alu) (width size : Nat) :=
  let limbs := op.right (op.plus width 7) 3
  op.plus (op.left (op.mul limbs limbs) 2) (op.right (op.plus size 8) 3)

private theorem cost.eq {n : Nat} (small : n ≤ 66) : cost rv n (6*n) = explicitFee n := by
  have limbs : rv.right (rv.plus n 7) 3 = VM.units n := by
    rw [show rv.plus n 7 = n+7 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.shiftRight_eq_div_pow _ _
  have units : VM.units n ≤ 9 := by unfold VM.units; omega
  have sq : rv.mul (VM.units n) (VM.units n) = (VM.units n)^2 := by
    rw [Nat.pow_two]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul units units) (by decide))
  have bound : (VM.units n)^2 ≤ 81 := by rw [Nat.pow_two]; exact Nat.mul_le_mul units units
  unfold cost explicitFee
  dsimp only
  rw [limbs, sq, show rv.plus (6*n) 8 = 6*n+8 from Nat.mod_eq_of_lt (by omega),
    show rv.right (6*n+8) 3 = VM.units (1+6*n) by
      change (6*n+8) >>> 3 = _
      rw [Nat.shiftRight_eq_div_pow]
      unfold VM.units
      omega]
  have size : VM.units (1+6*n) ≤ 50 := by unfold VM.units; omega
  simp only [rv, add, slli, Nat.shiftLeft_eq]
  omega

private theorem costRegs.regs (op : Alu) (w : Registers) (width n balance : Nat) :
    let t := costRegs op w width n balance
    t 10 = balance ∧ t 11 = cost op width n ∧ t 9 = w 9 ∧ t 18 = n :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem Live.cost (live : Live domain v w pc m) (op : Alu) (width n balance : Nat) :
    Live domain v (costRegs op w width n balance) pc m := by
  refine ⟨?_, live.machine, live.reader⟩
  unfold costRegs
  iterate 10 refine Frame.put ?_ _ _ (by decide)
  exact live.toFrame

theorem ExplicitCode.checkPrice (code : ExplicitCode (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+437) w m) (live : Live domain v w pc m)
    (state : VerifyMachine domain v m work) (small : width.toNat ≤ 66)
    (savedWidth : readLE m 1 (base v+560) = width.toNat)
    (size : readLE m 8 (base v+24) = 6*width.toNat) :
    if work.remaining.toNat < explicitFee width.toNat then Answer text domain s v pc m false
    else ∃ t, Live domain v t pc m ∧ t 9 = w 9 ∧ t 18 = 6*width.toNat ∧
      t 10 = work.remaining.toNat ∧ t 11 = explicitFee width.toNat ∧
      Link.AtPC text domain s (fuel+11) (policy+448) t m := by
  have := live.stack.top
  have := live.stack.fits 2
  have := state.room
  let t := costRegs rv w width.toNat (6*width.toNat) work.remaining.toNat
  have held := live.cost rv width.toNat (6*width.toNat) work.remaining.toNat
  obtain ⟨balance, price, start, len⟩ :=
    costRegs.regs rv w width.toNat (6*width.toNat) work.remaining.toNat
  rw [cost.eq small] at price
  have check : Link.AtPC text domain s (fuel+11)
      (if work.remaining.toNat < explicitFee width.toNat then policy+987 else policy+448) t m := by
    apply hit.then_segment image (by decide)
    rw [code.price, live.sp, live.machine,
      show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) savedWidth ?_
    refine Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) size ?_
    refine Link.Reaches.load (fun k lo hi => state.mapped k (by omega) (by omega)) state.left ?_
    dsimp only
    rw [price]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rw [if_pos (by assumption)] at check
    exact held.toFrame.abort layout image check
  rw [if_neg (by assumption)] at check
  exact ⟨t, held, start, len, balance, price, check⟩

private theorem chargeRegs.regs (op : Alu) (w : Registers) (spent table p : Nat) :
    let t := chargeRegs op w spent table p
    Preserved w t ∧ t 10 = op.subWord (w 10) (w 11) ∧
      t 13 = op.plus (op.signed 32 spent) (w 11) ∧ t 12 = table ∧ t 11 = p := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  unfold chargeRegs
  iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

theorem ExplicitCode.debit {fee : Nat} (code : ExplicitCode (loadLinked text 0) policy take)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+448) w m) (live : Live domain v w pc m)
    (state : VerifyMachine domain v m work) (header : Mapped domain 24 (v 11))
    (balance : w 10 = work.remaining.toNat) (price : w 11 = fee) (enough : fee ≤ work.remaining.toNat)
    (ptr : readLE m 8 (v 10+8) = table) (input : readLE m 8 (v 11) = p) :
    let z := receipt v m (bodyCost work fee)
    ∃ t, Live domain v t pc z ∧ t 9 = w 9 ∧ t 18 = w 18 ∧ t 12 = table ∧ t 11 = p ∧
      Link.AtPC text domain s (fuel+7) (policy+455) t z := by
  have := state.room
  have := state.above
  obtain ⟨held, left, spent, reg, data⟩ := chargeRegs.regs rv w work.spent.toNat table p
  refine ⟨_, live.keep held (fun i _ hi => receipt_outside _ _ _ _ (by omega)),
    held 9 rfl, held 18 rfl, reg, data, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.charge, live.machine, live.reader,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (live.stack.fits 11),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => state.mapped k (by omega) (by omega)) state.spent ?_
  refine Link.Reaches.load (fun k lo hi => state.mapped k (by omega) (by omega)) ptr ?_
  refine Link.Reaches.load (fun k lo hi => header k (by omega) (by omega)) input ?_
  dsimp only
  rw [spent, left, balance, price]
  exact Link.Reaches.store (addPrice work.spent (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt))
    (.store (sub_units work.remaining enough) (.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve
