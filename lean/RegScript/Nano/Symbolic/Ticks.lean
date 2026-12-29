import RegScript.Nano.Symbolic.Paths
import RegScript.Nano.Admission.HeaderFacts

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide

/-- Stay concrete until paths with different costs meet. -/
inductive Ticks where
  | known (n : Nat)
  | word (x : BVExpr w)

namespace Ticks

def eval (env : BVExpr.Assignment) : Ticks → Nat
  | .known n => n
  | .word x => (x.eval env).toNat

private def width : Ticks → Nat
  | .known n => n.log2 + 1
  | @word w _ => w

private def widen (n : Nat) : Ticks → BVExpr n
  | .known k => .const (BitVec.ofNat n k)
  | .word x => .extract 0 n x

private theorem widen_eq (env : BVExpr.Assignment) (x : Ticks) (h : x.width ≤ n) :
    ((widen n x).eval env).toNat = x.eval env := by
  cases x with
  | known k =>
    have lt := Nat.lt_of_lt_of_le (show k < 2 ^ (k.log2 + 1) from Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    simp [widen, eval, Nat.mod_eq_of_lt lt]
  | word x =>
    have lt := BitVec.toNat_lt_twoPow_of_le (x := x.eval env) h
    simp [widen, eval, BitVec.extractLsb']
    exact Nat.mod_eq_of_lt lt

def select (p : BVExpr 1) (x y : Ticks) : Ticks :=
  match x,y with
  | .known a, .known b =>
    if a = b then x else
      let w := max x.width y.width
      .word (HeaderFacts.select p (widen w x) (widen w y))
  | _, _ =>
    let w := max x.width y.width
    .word (HeaderFacts.select p (widen w x) (widen w y))

theorem select_eq (env : BVExpr.Assignment) (p : BVExpr 1) (x y : Ticks) :
    (select p x y).eval env = if CompiledMerkle.flag env p then x.eval env else y.eval env := by
  have mux : ((HeaderFacts.select p (widen (max x.width y.width) x)
      (widen (max x.width y.width) y)).eval env).toNat =
      (if CompiledMerkle.flag env p then x.eval env else y.eval env) := by
    rw [HeaderFacts.select_eq, apply_ite BitVec.toNat, widen_eq env x (Nat.le_max_left ..),
      widen_eq env y (Nat.le_max_right ..)]
  unfold select
  split
  · split
    · subst_vars; simp
    · exact mux
  · exact mux

def charge (k : Nat) : Ticks → Paths Ticks
  | .known n => if k ≤ n then .done (.known (n-k)) else .reject
  | @word w x =>
    if k < 2^w then
      .split (.literal (.bin x .ult (.const (BitVec.ofNat w k)))) .reject
        (.done (.word (.bin x .add (.const (-(BitVec.ofNat w k))))))
    else .reject

theorem charge_eq (env : BVExpr.Assignment) (k : Nat) (x : Ticks) :
    ((charge k x).eval env).map (eval env) =
      if k ≤ x.eval env then some (x.eval env - k) else none := by
  cases x with
  | known n =>
    change _ = if k ≤ n then some (n-k) else none
    rw [charge]
    split <;> rfl
  | @word w x =>
    change _ = if k ≤ (x.eval env).toNat then some ((x.eval env).toNat - k) else none
    rw [charge]
    split
    · rename_i small
      simp [Paths.eval, BVLogicalExpr.eval_literal, BVPred.eval, BitVec.ult,
        Nat.mod_eq_of_lt small]
      split
      · rename_i lt; simp [Nat.not_le_of_lt lt]
      · rename_i ge
        have ok : BitVec.ofNat w k ≤ x.eval env := by
          simp [BitVec.le_def, Nat.mod_eq_of_lt small]; omega
        simp [eval, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le ok,
          Nat.mod_eq_of_lt small, Nat.le_of_not_lt ge]
    · have bound := (x.eval env).isLt
      rw [if_neg (by omega)]
      rfl

end Ticks
end RegScript.NanoBase.Symbolic
