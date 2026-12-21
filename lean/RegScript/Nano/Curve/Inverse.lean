import RegScript.Nano.Curve.Field

namespace RegScript.NanoBase.Inverse
open Std.Tactic.BVDecide Field VM.Schnorr

private abbrev W (w : Nat) := BVExpr w
private def rem (x y : W w) : W w := .bin x .umod y
private def quot (x y : W w) : W w := .bin x .udiv y
private def coef (p q x y : W w) := sub p x (CurveRoot.product p q y)

private theorem rem_eq (x y : W w) (a) : nat a (rem x y) = nat a x % nat a y := by simp [rem, nat]
private theorem quot_eq (x y : W w) (a) : nat a (quot x y) = nat a x / nat a y := by
  simp [quot, nat, BitVec.toNat_udiv]

private theorem coef_eq (p q x y : W w) (a) (hp : 0 < nat a p) (X Y : Int)
    (hx : val a x = X % val a p) (hy : val a y = Y % val a p) :
    val a (coef p q x y) = (X - val a q * Y) % val a p := by
  have small : nat a (CurveRoot.product p q y) ≤ nat a p :=
    Nat.le_of_lt (by rw [nat, CurveRoot.product_eq _ _ _ a hp]; exact Nat.mod_lt _ hp)
  rw [coef, sub_eq _ _ _ _ hp small, Field.product_eq _ _ _ _ hp, hx, hy]
  have mul : val a q * (Y % val a p) % val a p = val a q * Y % val a p := by
    rw [Int.mul_emod (val a q) (Y % val a p), Int.emod_emod, ← Int.mul_emod]
  rw [mul, Int.sub_emod_emod, Int.emod_sub_emod]

private def stop (g x : W w) : W (1+w) :=
  .append (.un .not (nonzero (.bin g .xor (.const 1)))) x rfl

def read (v : BitVec (1+w)) : Option Int :=
  if v.getLsbD w then some (Int.ofNat ((v.extractLsb' 0 w).toNat)) else none

private theorem stop_eq (g x : W w) (a) (hw : 0 < w) :
    read ((stop g x).eval a) = if nat a g = 1 then some (val a x) else none := by
  have one : (g.eval a ^^^ (1 : BitVec w)).toNat = 0 ↔ nat a g = 1 := by
    rw [show (0 : Nat) = (0 : BitVec w).toNat from rfl, BitVec.toNat_inj]
    change (g.eval a ^^^ (1 : BitVec w) = 0#w) ↔ _
    rw [BitVec.xor_eq_zero_iff]
    rw [← BitVec.toNat_inj]
    simp [nat, BitVec.toNat_one hw]
  simp only [stop, read, BVExpr.eval_append, BitVec.getLsbD_append, Nat.lt_irrefl,
    if_false, Nat.sub_self, BitVec.extractLsb'_append_eq_right, BVExpr.eval_un, BVUnOp.eval_not,
    BitVec.getLsbD_not, nonzero_eq]
  change (if !decide (nat a (.bin g .xor (.const 1)) ≠ 0) then _ else _) = _
  have z : nat a (.bin g .xor (.const 1)) = 0 ↔ nat a g = 1 := by
    simpa only [nat, BVExpr.eval_bin, BVExpr.eval_const, BVBinOp.eval_xor] using one
  by_cases h : nat a g = 1
  · rw [if_pos (by simp; exact z.mpr h), if_pos h]; rfl
  · rw [if_neg (by simp; exact fun hz => h (z.mp hz)), if_neg h]

/-- Two Euclidean divisions decrease the denominator's bit extent by at
least one. Unrolled depth depends only on the input width. The tags
handle zero and non-unit denominators at any intermediate round. -/
def program (p : W w) : Nat → W w → W w → W w → W w → W (1+w)
  | 0, g, _, x, _ => stop g x
  | k+1, g, b, x, y =>
    let r := rem g b
    let z := coef p (quot g b) x y
    let endPair := program p k r (rem b r) z (coef p (quot b r) y z)
    CurveRoot.pick (nonzero b) (CurveRoot.pick (nonzero r) endPair (stop b y)) (stop g x)

private theorem halves {b r n : Nat} (bound : b < 2^(n+1)) (smaller : r < b) (pos : 0 < r) :
    b % r < 2^n := by
  rw [Nat.pow_succ] at bound
  by_cases mid : r < 2^n
  · exact Nat.lt_trans (Nat.mod_lt _ pos) mid
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_lt smaller), Nat.mod_eq_of_lt (show b-r < r by omega)]
    omega

theorem program_eq (p g b x y : W w) (a) (k : Nat) (hw : 0 < w) (hp : 0 < nat a p)
    (fit : nat a b < 2^k) (X Y : Int)
    (hx : val a x = X % val a p) (hy : val a y = Y % val a p) :
    read ((program p k g b x y).eval a) =
      inverseAux nativeArithmetic (nat a p) (nat a g) (nat a b) X Y := by
  induction k generalizing g b x y X Y with
  | zero =>
    have zb : nat a b = 0 := by simpa using fit
    rw [program, stop_eq _ _ _ hw, inverseAux, dif_pos zb, hx]
    rfl
  | succ k ih =>
    rw [program, CurveRoot.pick_eq, nonzero_eq]
    by_cases zb : nat a b = 0
    · rw [if_neg (by simp [zb]), inverseAux, dif_pos zb, stop_eq _ _ _ hw, hx]
      rfl
    · have bp := Nat.pos_of_ne_zero zb
      rw [if_pos (by simp [zb]), inverseAux, dif_neg zb, CurveRoot.pick_eq, nonzero_eq]
      let r := rem g b
      let z := coef p (quot g b) x y
      let Z := X - (Int.ofNat (nat a g / nat a b))*Y
      have hz : val a z = Z % val a p := by
        dsimp only [z]
        rw [coef_eq _ _ _ _ a hp X Y hx hy]
        unfold val Z
        rw [quot_eq]
        rfl
      change read (if decide (nat a r ≠ 0) then _ else _) =
        inverseAux nativeArithmetic (nat a p) (nat a b) (nat a g % nat a b) Y Z
      by_cases zr : nat a r = 0
      · rw [if_neg (by simp [zr]), stop_eq _ _ _ hw, ← rem_eq g b a, inverseAux, dif_pos zr, hy]
        rfl
      · rw [if_pos (by simp [zr]), ← rem_eq g b a, inverseAux, dif_neg zr]
        have hr := Nat.pos_of_ne_zero zr
        have fit' : nat a (rem b r) < 2^k := by
          rw [rem_eq]
          exact halves fit (by dsimp only [r]; rw [rem_eq]; exact Nat.mod_lt _ bp) hr
        apply ih _ _ _ _ fit' _ _ hz
        rw [coef_eq _ _ _ _ a hp Y Z hy hz]
        unfold val
        rw [quot_eq]
        rfl

private def expression (w : Nat) : W (1+w) :=
  let p : W w := .var 0
  program p w p (.var 1) (.const 0) (rem (.const 1) p)

def circuit (w : Nat) := Circuit.wordProgram (expression w)

def evaluate (w p z : Nat) :=
  let a : BVExpr.Assignment := .branch 1 (.leaf ⟨BitVec.ofNat w p⟩) (.leaf ⟨BitVec.ofNat w z⟩)
  read ((circuit w).compute a)

theorem evaluate_eq (w p z : Nat) (hw : 0 < w) (hp : 0 < p) (bound : p < 2^w) (bz : z < 2^w) :
    evaluate w p z = invertWith nativeArithmetic p z := by
  let a : BVExpr.Assignment := .branch 1 (.leaf ⟨BitVec.ofNat w p⟩) (.leaf ⟨BitVec.ofNat w z⟩)
  let m : W w := .var 0
  let b : W w := .var 1
  have hm : nat a m = p := by simp [nat,m,a,BVExpr.Assignment.get,Lean.RArray.get,Nat.ble,Nat.mod_eq_of_lt bound]
  have hb : nat a b = z := by simp [nat,b,a,BVExpr.Assignment.get,Lean.RArray.get,Nat.ble,Nat.mod_eq_of_lt bz]
  change read ((Circuit.wordProgram (expression w)).compute a) = _
  rw [Circuit.compute_eq]
  change read ((program m w m b (.const 0) (rem (.const 1) m)).eval a) = _
  rw [program_eq _ _ _ _ _ a w hw (by rwa [hm]) (by rwa [hb]) 0 1, hm, hb]
  · rfl
  · simp [val,nat]
  · simp [val, nat, rem, BitVec.toNat_umod, BitVec.toNat_one hw]

def inverse (p z : Nat) : Option Int :=
  if p = 0 then (if z = 1 then some 1 else none)
  else evaluate ((max p z).log2+1) p z

theorem inverse_eq : inverse = invertWith nativeArithmetic := by
  funext p z
  by_cases h : p = 0
  · subst p
    rw [inverse, if_pos rfl, invertWith, inverseAux]
    by_cases hz : z = 0
    · subst z; decide
    · simp only [hz, ↓reduceDIte, nativeArithmetic, Nat.zero_mod, Nat.zero_div]
      rw [inverseAux, dif_pos rfl]
      simp
  · rw [inverse, if_neg h]
    exact evaluate_eq _ _ _ (by omega) (Nat.pos_of_ne_zero h)
      (Nat.lt_of_le_of_lt (Nat.le_max_left ..) Nat.lt_log2_self)
      (Nat.lt_of_le_of_lt (Nat.le_max_right ..) Nat.lt_log2_self)

end RegScript.NanoBase.Inverse
