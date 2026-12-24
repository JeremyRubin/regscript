import ExecPolicyVerifyExit
import WalkLoopFee

/-! VERIFY prices the resolved span, which can exceed a loop's
  one-byte width. Derive nonwrapping rounding from the live span. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

open WalkBatch CSource.Charge

variable {work : Work} {n : Nat}

theorem price (value : SourceOp.Borrow domain m p bs)
    (room : v 10+360 ≤ 2^64) (clear : SourceOp.MeterClear (v 10) p bs.length) :
    units rv bs.length = VM.units bs.length := by
  have := value.room
  unfold SourceOp.MeterClear at clear
  change (add bs.length 7 >>> 3) = _
  rw [show add bs.length 7 = bs.length+7 from Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rfl

theorem VerifyCode.balance (code : VerifyCode (loadLinked text 0) policy operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+145) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10)
    (room : v 10+360 ≤ 2^64) (mapped : Mapped domain 360 (v 10))
    (balance : readLE m 4 (v 10+20) = work.remaining.toNat)
    (size : readLE m 8 (base v+24) = n) (unitsEq : units rv n = VM.units n) :
    Link.AtPC text domain s (fuel+5)
      (if work.remaining.toNat < VM.units n then policy+987 else policy+150)
      (costRegs rv w n work.remaining.toNat) m := by
  have := frame.stack.top
  have := frame.stack.fits 2
  apply hit.then_segment image (by decide)
  rw [code.cost, machine, frame.sp,
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => frame.stack.mapped k (by omega) (by omega)) size ?_
  refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) balance ?_
  dsimp only
  rw [show costRegs rv w n work.remaining.toNat 12 = VM.units n from unitsEq]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem addPrice (x : UInt32) (small : n < 2^32) :
    rv.low (rv.plus (rv.signed 32 x.toNat) n) = (x+n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' small
  simp only [rv, add, sx, UInt32.toNat_add, cast]
  split <;> omega

theorem VerifyCode.paid (code : VerifyCode (loadLinked text 0) policy operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+150) w m)
    (machine : w 8 = v 10) (room : v 10+360 ≤ 2^64) (mapped : Mapped domain 360 (v 10))
    (spent : readLE m 4 (v 10+16) = work.spent.toNat) (size : w 10 = n)
    (balance : w 11 = work.remaining.toNat) (amount : w 12 = VM.units n)
    (enough : VM.units n ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+6) (if n = 0 then policy+597 else policy+156)
      (chargedRegs rv w work.spent.toNat) (receipt v m (bodyCost work (VM.units n))) := by
  apply hit.then_segment image (by decide)
  rw [code.debit, machine, show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) spent ?_
  have fields (op : Alu) : chargedRegs op w work.spent.toNat 12 =
      op.plus (op.signed 32 work.spent.toNat) (w 12) ∧
      chargedRegs op w work.spent.toNat 11 = op.subWord (w 11) (w 12) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, balance, amount, size]
  refine Link.Reaches.store (addPrice work.spent (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt))
    (Link.Reaches.store (sub_units work.remaining enough) ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
