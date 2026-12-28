import RegScript.Nano.Symbolic.Value

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide

/-- Leaves contain symbolic results. Only evaluation chooses a path. -/
inductive Paths (α : Type) where
  | reject
  | done (v : α)
  | split (test : Predicate) (yes no : Paths α)

namespace Paths

def bind (p : Paths α) (f : α → Paths β) : Paths β :=
  match p with
  | .reject => .reject
  | .done a => f a
  | .split test yes no => .split test (yes.bind f) (no.bind f)

instance : Monad Paths where
  pure := done
  bind := bind

def eval (env : BVExpr.Assignment) : Paths α → Option α
  | .reject => none
  | .done v => some v
  | .split test yes no => if test.eval env then yes.eval env else no.eval env

theorem eval_bind (env : BVExpr.Assignment) (p : Paths α) (f : α → Paths β) :
    eval env (p >>= f) = (eval env p).bind (fun a => eval env (f a)) := by
  change eval env (bind p f) = _
  induction p with
  | reject | done => rfl
  | split test yes no hy hn =>
    simp only [bind,eval,hy,hn]
    split <;> rfl

def check : Option Checked → Paths Value
  | none => .reject
  | some out => .split out.valid (.done out.data) .reject

theorem check_eq (env : BVExpr.Assignment) (out : Option Checked) :
    ((check out).eval env).map (readValue env) = out.bind (Checked.eval env) := by
  cases out with
  | none => rfl
  | some r =>
    simp only [check,eval,Checked.eval,Option.bind_some]
    split <;> rfl

def accept (post : α → Predicate) : Paths α → Predicate
  | .reject => .const false
  | .done v => post v
  | .split test yes no => .ite test (accept post yes) (accept post no)

theorem accept_eq (env : BVExpr.Assignment) (p : Paths α) (post : α → Predicate) :
    (accept post p).eval env =
      ((p.eval env).map fun x => (post x).eval env).getD false := by
  induction p with
  | reject | done => rfl
  | split test yes no hy hn =>
    simp only [accept,eval,BVLogicalExpr.eval_ite,hy,hn]
    cases test.eval env <;> rfl

theorem rows_eq (p : Paths α) (post : α → Predicate) (i : Nat) (rows : Array WordSchedule.Row)
    (compiled : WordSchedule.compile (accept post p) = .ok (i,rows))
    (env : BVExpr.Assignment) :
    (WordSchedule.reconstruct i rows).map (BVLogicalExpr.eval env) =
      some (((p.eval env).map fun x => (post x).eval env).getD false) := by
  rw [WordSchedule.compile_correct _ _ _ compiled,accept_eq]

theorem bind_rel {env : BVExpr.Assignment} {p : Paths α} {q : Option β}
    {r : α → β → Prop} {s : γ → δ → Prop} {f : α → Paths γ} {g : β → Option δ}
    (input : Option.Rel r (p.eval env) q)
    (step : ∀ a b, r a b → Option.Rel s ((f a).eval env) (g b)) :
    Option.Rel s (eval env (p >>= f)) (q.bind g) := by
  rw [eval_bind]
  generalize p.eval env = x at input ⊢
  cases input with
  | none => constructor
  | some h => exact step _ _ h

end Paths
end RegScript.NanoBase.Symbolic
