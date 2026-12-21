import RegScript.Nano.Curve.Root

/-! Circuits for arithmetic on reduced residues. Composite moduli use
the same representation as prime moduli. -/
namespace RegScript.NanoBase.Field
open Std.Tactic.BVDecide

def nat (a : BVExpr.Assignment) (x : BVExpr w) := (x.eval a).toNat
def val (a : BVExpr.Assignment) (x : BVExpr w) : Int := nat a x

def widen (x : BVExpr w) : BVExpr (1+w) := .append (.const 0#1) x rfl
theorem widen_eq (x : BVExpr w) (a) : nat a (widen x) = nat a x := by
  simp [nat, widen, BitVec.toNat_append]

private def minus (x y : BVExpr w) : BVExpr w :=
  .bin x .add (.bin (.un .not y) .add (.const 1))

private theorem minus_eq (x y : BVExpr w) (a) :
    (minus x y).eval a = x.eval a - y.eval a := by
  simp [minus, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]

def sub (p x y : BVExpr w) : BVExpr w :=
  .extract 0 w (.bin (minus (.bin (widen x) .add (widen p)) (widen y)) .umod (widen p))

theorem sub_eq (p x y : BVExpr w) (a) (hp : 0 < nat a p) (hy : nat a y ≤ nat a p) :
    val a (sub p x y) = (val a x - val a y) % val a p := by
  have capx := (x.eval a).isLt
  have capp := (p.eval a).isLt
  change nat a x < 2^w at capx
  change nat a p < 2^w at capp
  have cap : nat a x + nat a p < 2^(1+w) := by rw [Nat.pow_add]; simp; omega
  have wz (z : BVExpr w) := widen_eq z a
  simp only [nat] at wz
  change ((nat a (sub p x y) : Nat) : Int) = _
  have diff : nat a (sub p x y) = (nat a x + nat a p - nat a y) % nat a p := by
    simp only [sub, nat, BVExpr.eval_extract, BVExpr.eval_bin, BVBinOp.eval_umod, minus_eq,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_umod, BitVec.toNat_sub,
      BVBinOp.eval_add, BitVec.toNat_add, wz]
    change (2^(1+w) - nat a y + (nat a x + nat a p) % 2^(1+w)) % 2^(1+w) % nat a p % 2^w = _
    rw [Nat.mod_eq_of_lt cap]
    have h : 2^(1+w) - nat a y + (nat a x + nat a p) = 2^(1+w) + (nat a x + nat a p - nat a y) := by omega
    rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt (show nat a x + nat a p - nat a y < 2^(1+w) by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hp) capp)
  rw [diff, Int.natCast_emod, Int.natCast_sub (show nat a y ≤ nat a x + nat a p by omega), Int.natCast_add]
  change ((val a x + val a p) - val a y) % val a p = _
  rw [show val a x + val a p - val a y = (val a x-val a y)+val a p by omega, Int.add_emod_right]

def add (p x y : BVExpr w) : BVExpr w :=
  .extract 0 w (.bin (.bin (widen x) .add (widen y)) .umod (widen p))

theorem add_eq (p x y : BVExpr w) (a) (hp : 0 < nat a p) :
    val a (add p x y) = (val a x + val a y) % val a p := by
  have cap : nat a x + nat a y < 2^(1+w) := by
    have := (x.eval a).isLt; have := (y.eval a).isLt
    rw [Nat.pow_add]; unfold nat; simp; omega
  have wz (z : BVExpr w) := widen_eq z a
  simp only [nat] at wz cap hp
  simp only [val, nat, add, BVExpr.eval_extract, BVExpr.eval_bin, BVBinOp.eval_add, BVBinOp.eval_umod,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_umod, BitVec.toNat_add, wz,
    Nat.mod_eq_of_lt cap, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hp) (p.eval a).isLt),
    Int.natCast_emod, Int.natCast_add]

theorem product_eq (p x y : BVExpr w) (a) (hp : 0 < nat a p) :
    val a (CurveRoot.product p x y) = (val a x * val a y) % val a p := by
  simp [val, nat, CurveRoot.product_eq p x y a hp]

/-- Reduce one bit at a time so equality works at every allocated width. -/
def nonzero (x : BVExpr w) : BVExpr 1 :=
  (List.range w).foldl (fun acc i => .bin acc .or (.extract i 1 x)) (.const 0)

theorem nonzero_eq (x : BVExpr w) (a) : ((nonzero x).eval a).getLsbD 0 = decide (nat a x ≠ 0) := by
  let step := fun (acc : BVExpr 1) i => BVExpr.bin acc .or (.extract i 1 x)
  have fold (is : List Nat) (acc : BVExpr 1) : ((is.foldl step acc).eval a).getLsbD 0 =
      ((acc.eval a).getLsbD 0 || is.any (x.eval a).getLsbD) := by
    induction is generalizing acc with
    | nil => simp
    | cons i is ih =>
      rw [List.foldl_cons, ih]
      simp [step, Bool.or_assoc]
  rw [nonzero, fold]
  rw [show ((BVExpr.const (0 : BitVec 1)).eval a).getLsbD 0 = false by rw [BVExpr.eval_const]; decide, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,h⟩ zero
    have z : x.eval a = 0 := BitVec.toNat_inj.mp zero
    simp [z] at h
  · intro nz
    apply Classical.byContradiction
    intro h
    apply nz
    change (x.eval a).toNat = (0 : BitVec w).toNat
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have off : (x.eval a).getLsbD i = false := by
      cases b : (x.eval a).getLsbD i with
      | false => rfl
      | true => exact False.elim (h ⟨i,hi,b⟩)
    simp [off]

end RegScript.NanoBase.Field
