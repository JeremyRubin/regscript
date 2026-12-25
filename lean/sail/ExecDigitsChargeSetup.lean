import ExecDigitsChargeCode

/-! The 32-bit receipt stores use the low words of signed loads.
  The 64-bit mask is the complement of a shifted all-ones word. -/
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

private theorem debitFields (op : Alu) (w : Registers) (spent ptr : Nat) :
    let r := debit op w spent ptr
    let t := loopRegs op r
    r 5 = op.plus (op.signed 32 spent) (w 13) ∧ r 17 = op.subWord (w 12) (w 13) ∧
      t 5 = op.plus (w 10) 0 ∧ t 14 = op.plus (w 2) 536 ∧
      t 15 = op.plus (op.plus (w 2) 536) (w 13) ∧
      t 16 = op.xor (op.leftWord (op.plus 0 (2^64-1)) (w 11)) (2^64-1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem spentWord (x : UInt32) {n : Nat} (small : n ≤ 64) :
    rv.low (rv.plus (rv.signed 32 x.toNat) n) = (x+n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  simp only [rv, add, sx, UInt32.toNat_add, cast]
  split <;> omega

private theorem leftWord (x : UInt32) {n : Nat} (enough : n ≤ x.toNat) :
    rv.low (rv.subWord (rv.signed 32 x.toNat) n) = (x-n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  have le : n.toUInt32 ≤ x := by rwa [UInt32.le_iff_toNat_le, cast]
  simp only [rv, subw, sx, UInt32.toNat_sub_of_le _ _ le, cast]
  split <;> split <;> omega

private theorem lowMask {n : Nat} (small : n ≤ 8) :
    rv.xor (rv.leftWord (rv.plus 0 (2^64-1)) n) (2^64-1) = 2^n-1 :=
  (show ∀ i : Fin 9, rv.xor (rv.leftWord (rv.plus 0 (2^64-1)) i.val) (2^64-1) =
    2 ^ i.val - 1 by decide +kernel) ⟨n, by omega⟩

theorem setup (code : DigitsCharge (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+383) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (offset : w 10 = off.toNat) (width : w 11 = f.width.toNat)
    (balance : w 12 = rv.signed 32 work.remaining.toNat) (count : w 13 = f.count)
    (cap : f.count ≤ 64) (narrow : f.width.toNat ≤ 8)
    (pointer : readLE m 8 (base v+16) = ptr)
    (data : PolicyOp.VerifyMachine domain v m work) (enough : f.count ≤ work.remaining.toNat) :
    let a := receipt v m (bodyCost work f.count)
    ∃ u, ByteCaller domain v u pc a ∧ u 10 = off.toNat ∧ u 5 = off.toNat ∧
      u 11 = f.width.toNat ∧ u 12 = ptr ∧ u 13 = f.count ∧ u 14 = base v+536 ∧
      u 15 = base v+536+f.count ∧ u 16 = 2^f.width.toNat-1 ∧ u 17 = 8 ∧
      Link.AtPC text domain s (fuel+14) (start+409) u a := by
  let t := loopRegs rv (debit rv w work.spent.toNat ptr)
  let a := receipt v m (bodyCost work f.count)
  have := active.stack.top
  have := active.stack.fits 2
  have := data.above
  have := data.room
  have frame : Frame domain v t pc m := by
    unfold t loopRegs debit
    iterate 11 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have live : ByteCaller domain v t pc a :=
    ⟨frame.keep (.refl _) (fun i lo hi => receipt_outside _ _ _ i (by omega)),
      active.machine, active.dest, active.reader⟩
  obtain ⟨spent, left, bit, dest, limit, mask⟩ := debitFields rv w work.spent.toNat ptr
  rw [count] at spent
  rw [balance, count] at left
  rw [offset, show rv.plus off.toNat 0 = off.toNat from
    Nat.mod_eq_of_lt (by have := off.toNat_lt; omega)] at bit
  rw [active.sp, show rv.plus (base v) 536 = base v+536 from Nat.mod_eq_of_lt (by omega)]
    at dest limit
  rw [count, show rv.plus (base v+536) f.count = base v+536+f.count from Nat.mod_eq_of_lt
    (by omega)] at limit
  rw [width, lowMask narrow] at mask
  refine ⟨t, live, offset, bit, width, rfl, count, dest, limit, mask, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.pay, active.machine, active.sp,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) pointer ?_
  dsimp only
  rw [spent, left]
  exact Link.Reaches.store (spentWord work.spent cap)
    (Link.Reaches.store (leftWord work.remaining enough) (Link.Reaches.tail _ _ _ _))

end DigitsCharge

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
