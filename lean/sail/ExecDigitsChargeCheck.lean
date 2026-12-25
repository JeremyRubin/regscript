import ExecDigitsChargeDecode

/-! A short input and an exhausted balance share a rejection exit.
  The budget load is signed, but the unsigned comparison is exact
  because the charge cannot exceed 64. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace DigitsCharge

open ReleaseDigitFields CSource.Charge
open WalkBatch (receipt bodyCost receipt_outside)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {start pc fuel byte ptr len : Nat} {hi lo off : UInt8} {work : Work}

variable {f : Fields}

theorem reject (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+825) w m) (frame : Frame domain v w pc m) :
    PolicyOp.Answer text domain s v pc m false := by
  have zero := hit.then_tail image (by decide) (byteCode.zero rv w)
  obtain ⟨t, kept, bit, done⟩ := (frame.put 10 _ (by decide)).finish layout image zero
  exact ⟨_, t, kept, bit, done⟩

private theorem spanRegs (op : Alu) (w : Registers) (off len : Nat) :
    span op w off len 12 = op.left len 3 ∧
    span op w off len 14 = op.plus (op.mul (w 11) (w 13)) off := ⟨rfl, rfl⟩

private theorem inputBits (small : len ≤ 520) : rv.left len 3 = 8*len := by
  change (len <<< 3) % 2^64 = _
  rw [Nat.shiftLeft_eq]
  omega

private theorem endBit (n : Nat) (small : n ≤ 64) (x off : UInt8) :
    rv.plus (rv.mul x.toNat n) off.toNat = off.toNat + x.toNat*n := by
  have := Nat.mul_le_mul (Nat.le_of_lt x.toNat_lt) small
  have := off.toNat_lt
  rw [show rv.mul x.toNat n = x.toNat*n from Nat.mod_eq_of_lt (by omega)]
  exact (Nat.mod_eq_of_lt (by omega : x.toNat*n + off.toNat < 2^64)).trans (Nat.add_comm _ _)

private theorem enough (x : UInt32) {n : Nat} (small : n ≤ 64) :
    rv.signed 32 x.toNat < n ↔ x.toNat < n := by
  simp only [rv, sx]
  split <;> omega

theorem check (code : DigitsCharge (loadLinked text 0) start)
    (byteCode : ByteCode (loadLinked text 0) start byte) (layout : Layout (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+375) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (width : w 11 = f.width.toNat) (count : w 13 = f.count) (cap : f.count ≤ 64)
    (offset : readLE m 1 (base v+1568) = off.toNat) (size : readLE m 8 (base v+24) = len)
    (small : len ≤ 520) (data : PolicyOp.VerifyMachine domain v m work) :
    if off.toNat+f.width.toNat*f.count > 8*len ∨ work.remaining.toNat < f.count then
      PolicyOp.Answer text domain s v pc m false
    else ∃ t, ByteCaller domain v t pc m ∧ t 10 = off.toNat ∧ t 11 = f.width.toNat ∧
      t 12 = rv.signed 32 work.remaining.toNat ∧ t 13 = f.count ∧
      Link.AtPC text domain s (fuel+6+2) (start+383) t m := by
  let r := span rv w off.toNat len
  have held : Frame domain v r pc m := by
    unfold r span
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have step : Link.AtPC text domain s (fuel+6)
      (if 8*len < off.toNat+f.width.toNat*f.count then start+825 else start+381) r m := by
    have := active.stack.top
    have := active.stack.fits 2
    apply hit.then_segment image (by decide)
    rw [code.range, active.sp,
      show rv.plus (base v) 1568 = base v+1568 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) offset ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) size ?_
    obtain ⟨first, last⟩ := spanRegs rv w off.toNat len
    dsimp only
    rw [first, last, width, count, inputBits small, endBit _ cap]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases outside : 8*len < off.toNat+f.width.toNat*f.count
  · rw [if_pos outside] at step
    rw [if_pos (Or.inl outside)]
    exact reject byteCode layout image step held
  rw [if_neg outside] at step
  let t := put r 12 (rv.signed 32 work.remaining.toNat)
  have frame : Frame domain v t pc m := held.put 12 _ (by decide)
  have pay : Link.AtPC text domain s (fuel+6+2)
      (if work.remaining.toNat < f.count then start+825 else start+383) t m := by
    have := data.room
    apply step.then_segment image (by decide)
    rw [code.budget, show r 8 = v 10 from active.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
    dsimp only
    rw [show put r 12 (rv.signed 32 work.remaining.toNat) 13 = f.count from count,
      show put r 12 (rv.signed 32 work.remaining.toNat) 12 = rv.signed 32 work.remaining.toNat from rfl]
    by_cases short : work.remaining.toNat < f.count
    · rw [if_pos ((enough _ cap).mpr short), if_pos short]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (mt (enough _ cap).mp short), if_neg short]
    exact Link.Reaches.tail _ _ _ _
  by_cases short : work.remaining.toNat < f.count
  · rw [if_pos short] at pay
    rw [if_pos (Or.inr short)]
    exact reject byteCode layout image pay frame
  rw [if_neg short] at pay
  rw [if_neg (not_or.mpr ⟨outside, short⟩)]
  exact ⟨t, ⟨frame, active.machine, active.dest, active.reader⟩, rfl, width, rfl, count, pay⟩

end DigitsCharge

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
