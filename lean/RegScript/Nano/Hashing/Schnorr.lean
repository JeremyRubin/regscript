import RegScript.Nano.Curve.Ladder
import RegScript.Nano.Curve.Inverse

namespace RegScript.NanoBase.SchnorrCircuit
open Std.Tactic.BVDecide VM.Schnorr Field PointCircuit

abbrev Word (w : Nat) := BVExpr w
abbrev Bit := BVExpr 1
def flag (a : BVExpr.Assignment) (b : Bit) := (b.eval a).getLsbD 0
private def rem (x p : Word w) : Word w := .bin x .umod p
private theorem rem_eq (a) (x p : Word w) : nat a (rem x p) = nat a x % nat a p := by simp [rem,nat]

private def eqv (x y : Word w) : BVLogicalExpr := .literal (.bin x .eq y)
private def lt (x y : Word w) : BVLogicalExpr := .literal (.bin x .ult y)
private def band (x y : BVLogicalExpr) : BVLogicalExpr := .gate .and x y

private theorem eqv_eq (a) (x y : Word w) : (eqv x y).eval a = decide (nat a x = nat a y) := by
  change (x.eval a == y.eval a) = _
  exact Bool.eq_iff_iff.mpr (by simp [nat,BitVec.toNat_inj])

private theorem lt_eq (a) (x y : Word w) : (lt x y).eval a = decide (nat a x < nat a y) := rfl
private theorem band_eq (a) (x y : BVLogicalExpr) : (band x y).eval a = (x.eval a && y.eval a) := rfl

def root (p u : Word w) := CurveRoot.power p w u (.extract 2 w (.bin p .add (.const 1)))

private theorem root_eq (a) (p u : Word w) (hw : 0 < w) (hp : 0 < nat a p) (cap : nat a p + 1 < 2^w) :
    nat a (root p u) = rootWith nativeArithmetic (nat a p) (nat a u) := by
  let e : Word w := .extract 2 w (.bin p .add (.const 1))
  have ex : nat a e = (nat a p + 1)/4 := by
    unfold nat at *
    simp [e,BitVec.toNat_add,BitVec.toNat_one hw, Nat.mod_eq_of_lt cap,Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show ((p.eval a).toNat+1)/4 < 2^w by omega)]
  change ((CurveRoot.power p w u e).eval a).toNat = _
  rw [CurveRoot.power_eq _ _ _ _ w hp hw (e.eval a).isLt]
  exact congrArg (powMod nativeArithmetic (nat a p) (nat a u)) ex

structure Words (w : Nat) where
  p : Word w
  a : Word w
  b : Word w
  gx : Word w
  gy : Word w
  n : Word w
  key : Word w
  r : Word w
  s : Word w
  digest : Word w

def Words.params (v : Words w) (a : BVExpr.Assignment) : Parameters :=
  ⟨0,nat a v.p,nat a v.a,nat a v.b,nat a v.gx,nat a v.gy,nat a v.n⟩

private def bounds (v : Words w) : BVLogicalExpr :=
  band (band (band (lt v.key v.p) (lt v.r v.p)) (lt v.s v.n))
    (eqv (.extract 0 2 v.p) (.const 3))

private theorem bounds_eq (v : Words w) (a) : (bounds v).eval a =
    decide (nat a v.key < nat a v.p ∧ nat a v.r < nat a v.p ∧ nat a v.s < nat a v.n ∧ nat a v.p % 4 = 3) := by
  rw [bounds,band_eq,band_eq,band_eq,lt_eq,lt_eq,lt_eq,eqv_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  simp [nat]

private def rhs (v : Words w) : Word w :=
  let mul := CurveRoot.product v.p
  Field.add v.p (Field.add v.p (mul (mul v.key v.key) v.key) (mul v.a v.key)) v.b

private theorem rhs_eq (v : Words w) (a) (hp : 0 < nat a v.p) :
    nat a (rhs v) = (nat a v.key * nat a v.key * nat a v.key + nat a v.a * nat a v.key + nat a v.b) % nat a v.p := by
  apply Int.ofNat_inj.mp
  change val a (rhs v) = _
  rw [rhs, Field.add_eq _ _ _ _ hp, Field.add_eq _ _ _ _ hp, Field.product_eq _ _ _ _ hp,
    Field.product_eq _ _ _ _ hp, Field.product_eq _ _ _ _ hp]
  simp only [Int.emod_add_emod, Int.add_emod_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_mul]
  have normalize (x y p : Int) : x % p * y % p = x*y%p := by
    rw [Int.mul_emod (x%p) y,Int.emod_emod,← Int.mul_emod]
  have mul (x y z p : Int) : (x%p*y+z)%p = (x*y+z)%p := by
    rw [Int.add_emod, normalize, ← Int.add_emod]
  rw [Int.add_emod, mul, ← Int.add_emod]
  rfl

private def parity (x : Word w) : Bit := .extract 0 1 x

private theorem parity_eq (x : Word w) (a) : flag a (parity x) = decide (nat a x % 2 = 1) := by
  simp [flag,parity,nat,BitVec.getLsbD,Nat.testBit]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq]; exact decide_eq_true_iff.symm)

private theorem below (p b e : Nat) (hp : 0 < p) : powMod nativeArithmetic p b e < p := by
  rw [powMod]
  split
  · exact Nat.mod_lt _ hp
  · split
    · apply below _ _ _ hp
    · exact Nat.mod_lt _ hp
termination_by e
decreasing_by omega

private theorem affine (p x y : Int) (hp : 1 < p) :
    point nativeArithmetic p x y 1 = ⟨x%p,y%p,1⟩ := by
  change (if (1 : Int)%p = 0 then inf else ⟨x%p,y%p,(1 : Int)%p⟩) = _
  rw [Int.emod_eq_of_lt (by decide) hp]
  rfl

private def negativeKey (v : Words w) (candidate : Word w) : Wires w :=
  let negY := Field.sub v.p (.const 0) candidate
  ⟨rem v.key v.p,CurveRoot.pick (parity candidate) candidate negY,.const 1⟩

private def generator (v : Words w) : Wires w := ⟨rem v.gx v.p,rem v.gy v.p,.const 1⟩

private theorem generator_eq (v : Words w) (a) (hw : 0 < w) (hp : 1 < nat a v.p) :
    pointValue a (generator v) =
      point nativeArithmetic (val a v.p) (val a v.gx) (val a v.gy) 1 := by
  rw [affine _ _ _ (by unfold val; omega)]
  simp [generator,pointValue,val,nat,rem,BitVec.toNat_umod,BitVec.toNat_one hw]

private theorem negativeKey_eq (v : Words w) (a) (candidate : Word w) (hw : 0 < w)
    (hp : 1 < nat a v.p) (hr : nat a candidate < nat a v.p) :
    pointValue a (negativeKey v candidate) = point nativeArithmetic (val a v.p) (val a v.key)
      (-Int.ofNat (if nat a candidate % 2 = 1 then nat a v.p - nat a candidate else nat a candidate)) 1 := by
  have zero : 0 < nat a v.p := by omega
  have negY := Field.sub_eq v.p (.const 0) candidate a zero (Nat.le_of_lt hr)
  have key : val a (rem v.key v.p) = val a v.key % val a v.p := by simp [val,rem_eq]
  have uno : val a (.const (1 : BitVec w)) = 1 := by simp [val,nat,BitVec.toNat_one hw]
  have proj (b : Bit) (l r : Word w) : val a (CurveRoot.pick b l r) =
      if flag a b then val a l else val a r := by
    unfold val nat flag
    rw [CurveRoot.pick_eq]
    split <;> rfl
  rw [negativeKey,pointValue, key,uno,proj,parity_eq,negY]
  rw [affine _ _ _ (by unfold val; omega)]
  by_cases odd : nat a candidate % 2 = 1
  · have delta : (-Int.ofNat (nat a v.p - nat a candidate)) = val a candidate - val a v.p := by
      change -((nat a v.p - nat a candidate : Nat) : Int) = _
      rw [Int.natCast_sub (Nat.le_of_lt hr),Int.neg_sub]; rfl
    simp only [odd,decide_true,if_true,delta,Int.sub_emod_right,
      Int.emod_eq_of_lt (show 0 ≤ val a candidate by unfold val; omega)
        (show val a candidate < val a v.p by unfold val; omega)]
  · rw [if_neg (by simpa only [decide_eq_true_iff] using odd),if_neg odd]
    have zeroValue : val a (.const (0 : BitVec w)) = 0 := by simp [val,nat]
    rw [zeroValue,Int.zero_sub]; rfl

private def acc (v : Words w) (candidate : Word w) :=
  Ladder.ladder v.p v.a (generator v) (negativeKey v candidate) v.s (rem v.digest v.n)

private def inverse (p z : Word w) :=
  Inverse.program p w p z (.const 0) (rem (.const 1) p)

private theorem inverse_eq (p z : Word w) (a) (pw : 0 < w) (hp : 0 < nat a p) :
    Inverse.read ((inverse p z).eval a) = invertWith nativeArithmetic (nat a p) (nat a z) := by
  rw [inverse, Inverse.program_eq _ _ _ _ _ a w pw hp (z.eval a).isLt 0 1]
  · rfl
  · simp [val,nat]
  · simp [val,nat,rem,BitVec.toNat_umod,BitVec.toNat_one pw]

private def finish (p r : Word w) (v : Wires w) : BVLogicalExpr :=
  let inv := inverse p v.z
  let iz := BVExpr.extract 0 w inv
  let sq := CurveRoot.product p iz iz
  let x := CurveRoot.product p v.x sq
  let y := CurveRoot.product p (CurveRoot.product p v.y iz) sq
  band (lt (.const 0) v.z) (band (eqv (.extract w 1 inv) (.const 1))
    (band (eqv x r) (eqv (parity y) (.const 0))))

def check (v : Words w) :=
  let u := rhs v
  let candidate := root v.p u
  band (bounds v) (band (eqv (CurveRoot.product v.p candidate candidate) u)
    (finish v.p v.r (acc v candidate)))

private def finalResult := finalWith nativeArithmetic (invertWith nativeArithmetic)

private theorem finish_eq (p r : Word w) (v : Wires w) (a) (hw : 0 < w) (hp : 0 < nat a p) :
    (finish p r v).eval a = finalResult (nat a p) (val a r) (pointValue a v) := by
  let inv := inverse p v.z
  let iz := BVExpr.extract 0 w inv
  let sq := CurveRoot.product p iz iz
  let x := CurveRoot.product p v.x sq
  let y := CurveRoot.product p (CurveRoot.product p v.y iz) sq
  let tag := (inv.eval a).getLsbD w
  have status : decide (nat a (.extract w 1 inv) = nat a (.const (1 : BitVec 1))) = tag := by
    have hh (u : BitVec 1) : decide (u.toNat = 1) = u.getLsbD 0 := by
      have := u.isLt
      change u.toNat < 2 at this
      simp [BitVec.getLsbD,Nat.testBit,Nat.mod_eq_of_lt this]
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_iff,bne_iff_ne]; omega)
    change decide (((inv.eval a).extractLsb' w 1).toNat = 1) = _
    rw [hh]; simp [tag]
  have even : decide (nat a (parity y) = nat a (.const (0 : BitVec 1))) = decide (nat a y % 2 = 0) := by
    change decide (((y.eval a).extractLsb' 0 1).toNat = 0) = _
    simp [nat]; rfl
  have invResult := inverse_eq p v.z a hw hp
  change (if tag then some (val a iz) else none) = invertWith nativeArithmetic (nat a p) (nat a v.z) at invResult
  have square : val a sq = val a iz ^ 2 % val a p := by simp [sq, Field.product_eq _ _ _ _ hp,Int.pow_succ]
  have mulR (u t m : Int) : u*(t%m)%m = u*t%m := by rw [Int.mul_emod u (t%m),Int.emod_emod,← Int.mul_emod]
  have mulL (u t m : Int) : u%m*t%m = u*t%m := by rw [Int.mul_emod (u%m) t,Int.emod_emod,← Int.mul_emod]
  have vx : val a x = val a v.x * val a iz ^ 2 % val a p := by
    rw [show x = CurveRoot.product p v.x sq by rfl,Field.product_eq _ _ _ _ hp,square,mulR]
  have vy : val a y = val a v.y * val a iz ^ 3 % val a p := by
    rw [show y = CurveRoot.product p (CurveRoot.product p v.y iz) sq by rfl,
      Field.product_eq _ _ _ _ hp, Field.product_eq _ _ _ _ hp, square,mulL,mulR]
    congr 1
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl
  have xe : decide (nat a x = nat a r) = (val a v.x * val a iz ^ 2 % val a p == val a r) := by
    rw [← vx]; exact Bool.eq_iff_iff.mpr (by simp [val]; omega)
  have ye : decide (nat a y % 2 = 0) = ((val a v.y * val a iz ^ 3 % val a p) % 2 == 0) := by
    rw [← vy]; exact Bool.eq_iff_iff.mpr (by simp [val]; omega)
  unfold finish
  simp only [band_eq,lt_eq,eqv_eq]
  change (decide (0 < nat a v.z) && (decide _ && (decide (nat a x = nat a r) && decide _))) = _
  rw [status,even,xe,ye]
  unfold finalResult finalWith
  simp only [pointValue, val, Int.toNat_natCast] at invResult ⊢
  rw [← invResult]
  by_cases zero : nat a v.z = 0
  · cases tag <;> simp [zero]
  · have gt := Nat.pos_of_ne_zero zero
    cases tag <;> simp [zero,gt] <;> rfl

theorem check_eq (v : Words w) (a : BVExpr.Assignment) (width : 8 < 2^w) (hw : 0 < w)
    (cap : nat a v.p + 1 < 2^w) :
    (check v).eval a = checkUsing nativeArithmetic (rootWith nativeArithmetic)
      (invertWith nativeArithmetic) (multiplyAddWith nativeArithmetic)
      (v.params a) (nat a v.key) (nat a v.r) (nat a v.s) (fun _ => nat a v.digest) := by
  let u := rhs v
  let rt := root v.p u
  let test := nat a v.key < nat a v.p ∧ nat a v.r < nat a v.p ∧ nat a v.s < nat a v.n ∧ nat a v.p%4 = 3
  unfold check
  rw [band_eq,bounds_eq]
  by_cases good : test
  · obtain ⟨key,rx,sc,odd⟩ := good
    have pos : 1 < nat a v.p := by omega
    have hp : 0 < nat a v.p := by omega
    have hu := rhs_eq v a hp
    have rootVal := root_eq a v.p u hw hp cap
    have hr : nat a rt < nat a v.p := rootVal ▸ below _ _ _ hp
    have ac := Ladder.ladder_eq v.p v.a (generator v) (negativeKey v rt) v.s (rem v.digest v.n) a width hw hp
    rw [generator_eq _ _ hw pos,negativeKey_eq _ _ _ hw pos hr,rem_eq] at ac
    rw [band_eq,eqv_eq,finish_eq _ _ _ _ hw hp]
    change (decide test && (decide (nat a (CurveRoot.product v.p rt rt) = nat a u) &&
      finalResult (nat a v.p) (val a v.r) (pointValue a (acc v rt)))) = _
    rw [show decide test = true from decide_eq_true ⟨key,rx,sc,odd⟩,Bool.true_and,
      show nat a (CurveRoot.product v.p rt rt) = nat a rt*nat a rt%nat a v.p from CurveRoot.product_eq _ _ _ _ hp,
      show pointValue a (acc v rt) = _ from ac]
    change nat a rt = _ at rootVal
    change nat a u = _ at hu
    rw [rootVal,hu]
    simp only [checkUsing, Words.params, key,rx,sc,odd,and_self,if_true]
    have guardEq (cond : Prop) [Decidable cond] (out : Bool) :
        (decide cond && out) = (if cond then out else false) := by by_cases h : cond <;> simp [h]
    apply guardEq
  · unfold test at good
    simp only [checkUsing,Words.params,good,if_false,decide_false,Bool.false_and]

end RegScript.NanoBase.SchnorrCircuit
