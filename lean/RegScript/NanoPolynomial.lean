import RegScript.Nano.Curve.Field

namespace RegScript.NanoBase.Polynomial
open Field Std.Tactic.BVDecide

/-- Point formulas have explicit intermediate reductions. Compiling
reduces every arithmetic operation, which bounds all scratch words. -/
inductive Term (n : Nat)
  | arg (i : Fin n)
  | lit (c : Fin 9)
  | add (x y : Term n)
  | sub (x y : Term n)
  | mul (x y : Term n)
  | norm (x : Term n)

def eval (p : Int) (v : Fin n → Int) : Term n → Int
  | .arg i => v i
  | .lit c => c.val
  | .add x y => eval p v x + eval p v y
  | .sub x y => eval p v x - eval p v y
  | .mul x y => eval p v x * eval p v y
  | .norm x => eval p v x % p

def lower (p : BVExpr w) (v : Fin n → BVExpr w) : Term n → BVExpr w
  | .arg i => .bin (v i) .umod p
  | .lit c => .bin (.const (BitVec.ofNat w c.val)) .umod p
  | .add x y => Field.add p (lower p v x) (lower p v y)
  | .sub x y => Field.sub p (lower p v x) (lower p v y)
  | .mul x y => CurveRoot.product p (lower p v x) (lower p v y)
  | .norm x => lower p v x

theorem lower_eq (t : Term n) (p : BVExpr w) (v : Fin n → BVExpr w) (a)
    (width : 8 < 2^w) (hp : 0 < nat a p) :
    val a (lower p v t) = eval (val a p) (fun i => val a (v i)) t % val a p := by
  induction t with
  | arg => simp [lower,eval,val,nat,BitVec.toNat_umod]
  | lit c => simp [lower,eval,val,nat,BitVec.toNat_umod,Nat.mod_eq_of_lt (show c.val < 2^w by omega)]
  | add x y hx hy => rw [lower, Field.add_eq _ _ _ _ hp, hx, hy, eval, Int.emod_add_emod, Int.add_emod_emod]
  | sub x y hx hy =>
    have bound := Int.emod_lt_of_pos (eval (val a p) (fun i => val a (v i)) y) (by unfold val; omega : 0 < val a p)
    rw [← hy] at bound
    rw [lower, Field.sub_eq _ _ _ _ hp (by unfold val at bound; omega), hx, hy, eval,
      Int.emod_sub_emod, Int.sub_emod_emod]
  | mul x y hx hy => rw [lower, Field.product_eq _ _ _ _ hp, hx, hy, eval, ← Int.mul_emod]
  | norm x hx => simp [lower, eval, hx]

end RegScript.NanoBase.Polynomial
