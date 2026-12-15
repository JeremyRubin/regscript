import RegScript.NanoCircuitWord
import RegScript.Schnorr

namespace RegScript.NanoBase.CurveRoot
open Std.Tactic.BVDecide VM.Schnorr

private def extend (x : BVExpr w) : BVExpr (w+w) := .append (.const (0 : BitVec w)) x rfl

/-- Both factors are widened before multiplication. The remainder
always fits in the low half for a nonzero modulus. -/
def product (p x y : BVExpr w) : BVExpr w :=
  .extract 0 w (.bin (.bin (extend x) .mul (extend y)) .umod (extend p))

theorem product_eq (p x y : BVExpr w) (a : BVExpr.Assignment) (hp : 0 < (p.eval a).toNat) :
    ((product p x y).eval a).toNat =
      (x.eval a).toNat * (y.eval a).toNat % (p.eval a).toNat := by
  have bound := Nat.mul_lt_mul_of_lt_of_le (x.eval a).isLt (Nat.le_of_lt (y.eval a).isLt)
    (Nat.two_pow_pos w)
  rw [← Nat.pow_add] at bound
  have small := Nat.lt_trans (Nat.mod_lt ((x.eval a).toNat * (y.eval a).toNat) hp) (p.eval a).isLt
  simp only [product, extend, BVExpr.eval_extract, BVExpr.eval_bin, BVExpr.eval_append,
    BVExpr.eval_const, BVBinOp.eval_mul, BVBinOp.eval_umod, BitVec.extractLsb'_toNat,
    BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_append, show (0 : BitVec w).toNat = 0 by rfl,
    Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_zero, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt small]

private def pick (k : BVExpr 1) (x y : BVExpr w) : BVExpr w :=
  let mask := (.replicate w k (by simp) : BVExpr w)
  .bin (.bin x .and mask) .or (.bin y .and (.un .not mask))

private theorem pick_eq (k : BVExpr 1) (x y : BVExpr w) (a : BVExpr.Assignment) :
    (pick k x y).eval a = if (k.eval a).getLsbD 0 then x.eval a else y.eval a := by
  have rep {d : Nat} (h : d = 1*w) : (BVExpr.replicate w k h).eval a = ((k.eval a).replicate w).cast h.symm := by
    subst d; rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split <;> rename_i h <;>
    simp only [pick, BVExpr.eval_bin, BVExpr.eval_un, rep, BVUnOp.eval_not,
      BVBinOp.eval_or, BVBinOp.eval_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_replicate, BitVec.getLsbD_cast,
      Nat.one_mul, hi, decide_true, Bool.true_and, Nat.mod_one] <;> simp_all

private def half (e : BVExpr w) : BVExpr w := .extract 1 w e
private theorem half_eq (e : BVExpr w) (a : BVExpr.Assignment) :
    ((half e).eval a).toNat = (e.eval a).toNat / 2 := by
  have h := (e.eval a).isLt
  simp [half, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show (e.eval a).toNat / 2 < 2^w by omega)]

def power (p : BVExpr w) : Nat → BVExpr w → BVExpr w → BVExpr w
  | 0, _, _ => .bin (.const 1) .umod p
  | k+1, b, e =>
    let rest := power p k (product p b b) (half e)
    pick (.extract 0 1 e) (product p rest b) rest

theorem power_eq (p b e : BVExpr w) (a : BVExpr.Assignment) (k : Nat)
    (hp : 0 < (p.eval a).toNat) (hw : 0 < w) (he : (e.eval a).toNat < 2^k) :
    ((power p k b e).eval a).toNat =
      powMod nativeArithmetic (p.eval a).toNat (b.eval a).toNat (e.eval a).toNat := by
  induction k generalizing b e with
  | zero =>
    have zero : (e.eval a).toNat = 0 := by simp_all
    have one : 1 < 2^w := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
    rw [zero, powMod, if_pos rfl]
    simp [power, nativeArithmetic, BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt one]
  | succ k ih =>
    have fit : ((half e).eval a).toNat < 2^k := by rw [half_eq]; rw [Nat.pow_succ] at he; omega
    have rest := ih (product p b b) (half e) fit
    rw [product_eq _ _ _ _ hp, half_eq] at rest
    have bit : (((BVExpr.extract 0 1 e).eval a).getLsbD 0) = decide ((e.eval a).toNat % 2 ≠ 0) := by
      simp [BitVec.getLsbD, Nat.testBit]
      exact Bool.eq_iff_iff.mpr (by simp)
    rw [power, pick_eq, bit]
    by_cases zero : (e.eval a).toNat = 0
    · simp only [zero, Nat.zero_mod, ne_self_iff_false, decide_false, Bool.false_eq_true, if_false,
        Nat.zero_div] at *
      rw [rest, powMod, if_pos rfl, powMod, if_pos rfl]
    · rw [powMod, if_neg zero]
      by_cases even : (e.eval a).toNat % 2 = 0
      · simpa [even, nativeArithmetic] using rest
      · simp [even, nativeArithmetic, product_eq _ _ _ _ hp, rest]


private def expression (w : Nat) : BVExpr w :=
  let p := BVExpr.var (w := w) 0
  let exponent := BVExpr.extract 2 w (.bin p .add (.const 1))
  power p w (.var 1) exponent

def circuit (w : Nat) := Circuit.wordProgram (expression w)

private def input (w p u : Nat) : BVExpr.Assignment :=
  .branch 1 (.leaf ⟨BitVec.ofNat w p⟩) (.leaf ⟨BitVec.ofNat w u⟩)

def evaluate (w p u : Nat) := ((circuit w).compute (input w p u)).toNat

theorem evaluate_eq (w p u : Nat) (hw : 0 < w) (hp : 0 < p)
    (fit : p+1 < 2^w) (hu : u < 2^w) : evaluate w p u = rootWith nativeArithmetic p u := by
  let a := input w p u
  let m : BVExpr w := .var 0
  let b : BVExpr w := .var 1
  let e : BVExpr w := .extract 2 w (.bin m .add (.const 1))
  have modulus : (m.eval a).toNat = p := by
    simp [m, a, input, BVExpr.Assignment.get, Lean.RArray.get, Nat.ble, Nat.mod_eq_of_lt (show p < 2^w by omega)]
  have base : (b.eval a).toNat = u := by
    simp [b, a, input, BVExpr.Assignment.get, Lean.RArray.get, Nat.ble, Nat.mod_eq_of_lt hu]
  have exp : (e.eval a).toNat = (p+1)/4 := by
    simp [e, BitVec.toNat_add, modulus, Nat.mod_eq_of_lt fit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw)), Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show (p+1)/4 < 2^w by omega)]
  unfold evaluate circuit
  rw [Circuit.compute_eq]
  change ((power m w b e).eval a).toNat = _
  rw [power_eq _ _ _ _ _ (by rwa [modulus]) hw (e.eval a).isLt, modulus, base, exp]
  rfl

def root (p u : Nat) : Nat :=
  if p = 0 then 1 else evaluate ((max p u).log2 + 2) p u

theorem root_eq : root = rootWith nativeArithmetic := by
  funext p u
  by_cases h : p = 0
  · subst p; simp [root, rootWith, nativeArithmetic, powMod]
  · have bound := @Nat.lt_log2_self (max p u)
    rw [root, if_neg h]
    apply evaluate_eq _ _ _ (by omega) (by omega)
    all_goals rw [show (max p u).log2 + 2 = ((max p u).log2+1)+1 by omega, Nat.pow_succ]; omega

end RegScript.NanoBase.CurveRoot
