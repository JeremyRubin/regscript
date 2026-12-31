import RegScript.Nano.Meter.ExecMeter
import RegScript.Nano.Curve.Field
import RegScript.Nano.Admission.HeaderFacts

namespace RegScript.NanoBase.ArithmeticCharge
open Std.Tactic.BVDecide

/-- Two 64-bit read charges, one optional MUL tick, and an optional
dispatch tick fit in 66 bits before testing the public 32-bit budget. -/
def sum (enter : Bool) (left right : BVExpr 64) (wide : BVExpr 1) : BVExpr 66 :=
  let l : BVExpr 66 := .append (.const 0#2) left rfl
  let r : BVExpr 66 := .append (.const 0#2) right rfl
  .bin (.bin l .add r) .add (.bin (.extract 0 66 wide) .add (.const (BitVec.ofNat 66 enter.toNat)))

private theorem sum_eq (enter : Bool) (l r : BVExpr 64) (w : BVExpr 1) (a : BVExpr.Assignment) :
    ((sum enter l r w).eval a).toNat =
      (l.eval a).toNat+(r.eval a).toNat+(w.eval a).toNat+enter.toNat := by
  have hl := (l.eval a).isLt
  have hr := (r.eval a).isLt
  have hw := (w.eval a).isLt
  cases enter <;>
    simp only [sum,BVExpr.eval_bin,BVExpr.eval_append,BVExpr.eval_extract,BVExpr.eval_const,BVBinOp.eval_add,
      BitVec.toNat_add,BitVec.toNat_append,Nat.zero_mod,Nat.zero_shiftLeft,Nat.zero_or,
      BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofNat,Bool.toNat_false,Bool.toNat_true] <;> omega

def update (enter : Bool) (old : BVExpr 128) (left right : BVExpr 64) (wide : BVExpr 1) : BVExpr 129 :=
  let charge := sum enter left right wide
  let delta : BVExpr 128 := .append (.const 0#64)
    (.append (.const (BitVec.ofNat 32 enter.toNat)) (.extract 0 32 charge) rfl) rfl
  HeaderFacts.select (Field.nonzero (.extract 32 34 charge)) (.const 0) (ExecMeter.update old delta)

def expected (enter : Bool) (old : ExecMeter.Counters) (l r wide : Nat) : Option ExecMeter.Counters :=
  let n := l+r+wide+enter.toNat
  if n < 2^32 then ExecMeter.applyDelta old ⟨n.toUInt32,enter.toNat.toUInt32,0,0⟩ else none

theorem update_eq (enter : Bool) (old : BVExpr 128) (l r : BVExpr 64) (wide : BVExpr 1) (a : BVExpr.Assignment) :
    ExecMeter.answer ((update enter old l r wide).eval a) =
      expected enter (ExecMeter.unpack (old.eval a)) (l.eval a).toNat (r.eval a).toNat (wide.eval a).toNat := by
  let c := sum enter l r wide
  have overflow : ((Field.nonzero (.extract 32 34 c)).eval a).getLsbD 0 =
      decide (2^32 ≤ (c.eval a).toNat) := by
    rw [Field.nonzero_eq]
    simp only [Field.nat,BVExpr.eval_extract,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    have h := (c.eval a).isLt
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]; omega
  have packed (v count : BitVec 32) : ExecMeter.unpack (0#64 ++ (count ++ v)) = ⟨⟨v⟩,⟨count⟩,0,0⟩ := by
    simp only [ExecMeter.unpack,ExecMeter.Counters.mk.injEq,UInt32.toBitVec_inj.symm]; bv_normalize
  rw [update,HeaderFacts.select_eq]
  change ExecMeter.answer (if ((Field.nonzero (.extract 32 34 c)).eval a).getLsbD 0 then _ else _) = _
  rw [overflow]
  by_cases fits : (c.eval a).toNat < 2^32
  · rw [if_neg (by simpa using Nat.not_le_of_lt fits),ExecMeter.update_words]
    simp only [BVExpr.eval_append,BVExpr.eval_const,BVExpr.eval_extract,packed,expected,←sum_eq]
    rw [if_pos fits]
    congr 2
  · rw [if_pos (by simpa using Nat.le_of_not_gt fits)]
    simp only [expected,←sum_eq]; rw [if_neg fits]; simp [ExecMeter.answer]

end RegScript.NanoBase.ArithmeticCharge
