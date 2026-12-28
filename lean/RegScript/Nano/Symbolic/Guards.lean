import RegScript.Nano.Symbolic.Operands

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def span (n : Nat) (k : Bytes → Handler) : Handler :=
  fun args s => match Wire.span n args with
    | none => .reject
    | some (bs,rest) => k bs rest s

theorem span_eq (n : Nat) {k : Bytes → Handler} {g : Bytes → ReleaseMachine.Op Unit}
    (step : ∀ bs, Correct env ctx (k bs) (g bs)) :
    Correct env ctx (span n k) (ReleaseMachine.takeCode n >>= g) := by
  intro args s t h
  simp only [span, ReleaseMachine.takeCode, StateT.run, bind, StateT.bind]
  cases Wire.span n args with
  | none => exact .none
  | some p => exact step p.1 p.2 s t h

def charge (n : Nat) (k : Handler) : Handler :=
  fun args s => debit n s >>= k args

theorem charge_eq (n : Nat) {k : Handler} {g : ReleaseMachine.Op Unit}
    (step : Correct env ctx k g) :
    Correct env ctx (charge n k) (ReleaseMachine.debit n >>= fun _ => g) := by
  intro args s t h
  simp only [charge, debit, h.remaining, StateT.run, bind, StateT.bind, ReleaseMachine.debit]
  split
  · exact step args {s with remaining := t.remaining-n} {t with remaining := t.remaining-n}
      {h with remaining := rfl}
  · exact .none

def require (test : Predicate) : Handler
  | [], s => .split test (.done s) .reject
  | _::_, _ => .reject

theorem require_eq (test : Predicate) {p : Prop} [Decidable p]
    (ok : test.eval env = true ↔ p) :
    Correct env ctx (require test) (guard p) := by
  intro args s t h
  simp only [guard]
  split
  · rename_i yes
    cases args with
    | nil =>
      simp only [require, Paths.eval, if_pos (ok.mpr yes)]
      exact .some {h with code := rfl}
    | cons => exact .none
  · rename_i no
    cases args with
    | nil =>
      simp only [require, Paths.eval, if_neg (mt ok.mp no)]
      exact .none
    | cons => exact .none

end RegScript.NanoBase.Symbolic.Frame
