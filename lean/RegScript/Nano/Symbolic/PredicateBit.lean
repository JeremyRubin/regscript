import RegScript.Nano.Symbolic.Branch
import RegScript.Nano.Values.ReductionStep

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide CompiledMerkle

/-- A Boolean result is data. Materialize it on a wire instead of
forking the rest of the program for its two possible values. -/
def predicateBit : Predicate → BVExpr 1
  | .const b => .const (BitVec.ofBool b)
  | .literal (.getLsbD x i) => .extract i 1 x
  | .literal (.bin x .ult y) => ReductionStep.less x y
  | .literal (.bin x .eq y) => .un .not (ReductionStep.less (.const 0) (.bin x .xor y))
  | .not p => .un .not (predicateBit p)
  | .gate op p q =>
    let a := predicateBit p
    let b := predicateBit q
    match op with
    | .and => .bin a .and b
    | .or => .bin a .or b
    | .xor => .bin a .xor b
    | .beq => .un .not (.bin a .xor b)
  | .ite p x y => HeaderFacts.select (predicateBit p) (predicateBit x) (predicateBit y)

theorem predicateBit_eq (env : BVExpr.Assignment) (p : Predicate) :
    flag env (predicateBit p) = p.eval env := by
  induction p with
  | const b => simp [predicateBit, flag]
  | literal l =>
    cases l with
    | getLsbD x i => simp [predicateBit, flag, BVPred.eval]
    | bin x op y =>
      cases op with
      | ult => exact ReductionStep.less_eq _ _ _
      | eq =>
        have neg (x : BVExpr 1) : flag env (.un .not x) = !flag env x := by simp [flag]
        rw [predicateBit, neg, ReductionStep.less_eq]
        apply Bool.eq_iff_iff.mpr
        simpa [BVPred.eval, ← BitVec.toNat_inj] using
          (BitVec.xor_eq_zero_iff (x := x.eval env) (y := y.eval env))
  | not p ih => simp [predicateBit, flag, ← ih]
  | gate op p q hp hq =>
    cases op <;> simp [predicateBit, flag, Gate.eval, ← hp, ← hq]
    exact (show ∀ a b : Bool, (a ^^ b) = !(a == b) by decide) _ _
  | ite p x y hp hx hy =>
    rw [predicateBit, flag, HeaderFacts.select_eq, hp, BVLogicalExpr.eval_ite]
    cases BVLogicalExpr.eval env p
    · exact hy
    · exact hx

end RegScript.NanoBase.Symbolic
