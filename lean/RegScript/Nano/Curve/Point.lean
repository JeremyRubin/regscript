import RegScript.Nano.Curve.Polynomial

namespace RegScript.NanoBase.PointCircuit
open Std.Tactic.BVDecide VM.Schnorr Polynomial Field

structure Wires (w : Nat) where
  x : BVExpr w
  y : BVExpr w
  z : BVExpr w

def pointValue (a : BVExpr.Assignment) (q : Wires w) : Point := ⟨val a q.x,val a q.y,val a q.z⟩

def infinity : Wires w := ⟨.const 0,.const 1,.const 0⟩

theorem infinity_eq (a) (hw : 0 < w) : pointValue a (infinity : Wires w) = inf := by
  simp [pointValue,infinity,inf,val,nat,BitVec.toNat_one hw]

def pick (k : BVExpr 1) (q t : Wires w) : Wires w :=
  ⟨CurveRoot.pick k q.x t.x,CurveRoot.pick k q.y t.y,CurveRoot.pick k q.z t.z⟩

theorem pick_eq (k : BVExpr 1) (q t : Wires w) (a) : pointValue a (pick k q t) =
    if (k.eval a).getLsbD 0 then pointValue a q else pointValue a t := by
  unfold pick pointValue val nat
  simp only [CurveRoot.pick_eq]
  split <;> rfl

private abbrev E := Term 7
private instance : Add E := ⟨Term.add⟩
private instance : Sub E := ⟨Term.sub⟩
private instance : Mul E := ⟨Term.mul⟩
private theorem subVal (p v) (x y : E) : eval p v (x-y) = eval p v x - eval p v y := rfl
private theorem mulVal (p v) (x y : E) : eval p v (x*y) = eval p v x * eval p v y := rfl

private def pow (x : E) : Nat → E
  | 0 => .lit 1
  | n+1 => pow x n * x

private theorem pow_eq (p : Int) (v : Fin 7 → Int) (x : E) (n : Nat) :
    eval p v (pow x n) = (eval p v x)^n := by
  induction n with
  | zero => simp [pow,eval]
  | succ n ih => change eval p v (pow x n) * eval p v x = _; rw [ih, Int.pow_succ]

private def fields (a : BVExpr w) (q t : Wires w) (i : Fin 7) :=
  (#v[a,q.x,q.y,q.z,t.x,t.y,t.z] : Vector (BVExpr w) 7)[i]

private structure Formula where
  x : E
  y : E
  z : E

private def close (p : BVExpr w) (vs : Fin 7 → BVExpr w) (r : Formula) : Wires w :=
  let q : Wires w := ⟨lower p vs r.x,lower p vs r.y,lower p vs r.z⟩
  pick (nonzero q.z) q infinity

private theorem closed (p : BVExpr w) (vs : Fin 7 → BVExpr w) (r : Formula) (a)
    (width : 8 < 2^w) (hw : 0 < w) (hp : 0 < nat a p) :
    let e := eval (val a p) (fun i => val a (vs i))
    pointValue a (close p vs r) = point nativeArithmetic (val a p) (e r.x) (e r.y) (e r.z) := by
  dsimp only
  simp only [close, pick_eq, nonzero_eq, infinity_eq _ hw, point]
  have zero : nat a (lower p vs r.z) = 0 ↔
      eval (val a p) (fun i => val a (vs i)) r.z % val a p = 0 := by
    rw [← lower_eq r.z p vs a width hp]
    simp [val]
  by_cases h : nat a (lower p vs r.z) = 0
  · rw [if_neg (by simp [h])]
    split
    · rfl
    · rename_i nh; exact False.elim (nh (zero.mp h))
  · rw [if_pos (by simp [h])]
    split
    · rename_i eq; exact False.elim (h (zero.mpr eq))
    · simp only [pointValue, lower_eq _ p vs a width hp]
      rfl

private def doubling : Formula :=
  let a : E := .arg 0
  let x : E := .arg 1
  let y : E := .arg 2
  let z : E := .arg 3
  let s := Term.norm (.lit 4*x*pow y 2)
  let m := Term.norm (.lit 3*pow x 2 + a*pow z 4)
  let nx := Term.norm (pow m 2 - .lit 2*s)
  ⟨nx,m*(s-nx) - .lit 8*pow y 4,.lit 2*y*z⟩

def double (p a : BVExpr w) (q : Wires w) : Wires w :=
  pick (nonzero q.z) (close p (fields a q q) doubling) infinity

private def sumTerms :=
  let x : E := .arg 1
  let y : E := .arg 2
  let z : E := .arg 3
  let tx : E := .arg 4
  let ty : E := .arg 5
  let tz : E := .arg 6
  let u := Term.norm (x*pow tz 2)
  let s := Term.norm (y*pow tz 3)
  let h := Term.norm (tx*pow z 2-u)
  let r := Term.norm (ty*pow z 3-s)
  let v := Term.norm (u*pow h 2)
  let j := Term.norm (pow h 3)
  let nx := Term.norm (pow r 2 - j - .lit 2*v)
  ((h,r,⟨nx,r*(v-nx)-s*j,z*tz*h⟩) : E × E × Formula)

def add (p a : BVExpr w) (q t : Wires w) : Wires w :=
  let vs := fields a q t
  let (h,r,result) := sumTerms
  pick (nonzero q.z) (pick (nonzero t.z) (pick (nonzero (lower p vs h))
    (close p vs result) (pick (nonzero (lower p vs r)) infinity (double p a q))) q) t

theorem double_eq (p curve : BVExpr w) (q : Wires w) (a)
    (width : 8 < 2^w) (hw : 0 < w) (hp : 0 < nat a p) :
    pointValue a (double p curve q) =
      VM.Schnorr.double nativeArithmetic (val a p) (val a curve) (pointValue a q) := by
  rw [double, pick_eq, nonzero_eq, closed _ _ _ _ width hw hp, infinity_eq _ hw]
  by_cases z : nat a q.z = 0
  · simp [VM.Schnorr.double,pointValue,val,z]
  · rw [if_pos (by simp [z])]
    simp only [VM.Schnorr.double, nativeArithmetic, pointValue, show val a q.z ≠ 0 by unfold val; omega,
      if_false, Id.run, pure, Pure.pure]
    simp only [doubling,eval]
    rfl

theorem add_eq (p curve : BVExpr w) (q t : Wires w) (a)
    (width : 8 < 2^w) (hw : 0 < w) (hp : 0 < nat a p) :
    pointValue a (add p curve q t) =
      VM.Schnorr.add nativeArithmetic (val a p) (val a curve) (pointValue a q) (pointValue a t) := by
  rw [add]
  dsimp only
  simp only [pick_eq, nonzero_eq, closed _ _ _ _ width hw hp, infinity_eq _ hw,
    double_eq _ _ _ _ width hw hp]
  by_cases qz : nat a q.z = 0
  · simp [qz, VM.Schnorr.add, pointValue,val]
  by_cases tz : nat a t.z = 0
  · simp [qz,tz, VM.Schnorr.add, pointValue,val]
  rw [if_pos (by simp [qz]), if_pos (by simp [tz])]
  simp only [VM.Schnorr.add, nativeArithmetic,pointValue,
    show val a q.z ≠ 0 by unfold val; omega, show val a t.z ≠ 0 by unfold val; omega,
    if_false, Id.run, pure, Pure.pure]
  have nz (expr : E) : nat a (lower p (fields curve q t) expr) ≠ 0 ↔
      eval (val a p) (fun i => val a (fields curve q t i)) expr % val a p ≠ 0 := by
    rw [← lower_eq expr p _ a width hp]; simp [val]
  simp only [nz, sumTerms, eval, pow_eq, subVal, mulVal, Int.emod_emod, decide_eq_true_eq]
  simp only [ne_eq, ite_not]
  rfl

end RegScript.NanoBase.PointCircuit
