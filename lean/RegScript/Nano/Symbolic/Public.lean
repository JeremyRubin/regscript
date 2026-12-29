import RegScript.Nano.Symbolic.Guards

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def decoded (v : Option α) (k : α → Handler) : Handler :=
  match v with
  | none => fun _ _ => .reject
  | some a => k a

theorem decoded_eq (v : Option α) {k : α → Handler} {g : α → ReleaseMachine.Op Unit}
    (step : ∀ a, Correct env ctx (k a) (g a)) :
    Correct env ctx (decoded v k) (liftM v >>= g) := by
  cases v with
  | none => intro args s t _; exact .none
  | some a => exact step a

def ensure (p : Prop) [Decidable p] (k : Handler) : Handler :=
  if p then k else fun _ _ => .reject

theorem ensure_eq (p : Prop) [Decidable p] {k : Handler} {g : ReleaseMachine.Op Unit}
    (step : p → Correct env ctx k g) :
    Correct env ctx (ensure p k) (guard p >>= fun _ => g) := by
  simp only [ensure, guard]
  split
  · rename_i hp
    exact step hp
  · intro args s t _
    exact .none

def lastStep (body : State → Paths State) : Handler
  | [], s => body s
  | _::_, _ => .reject

theorem lastStep_eq {body : State → Paths State} {op : ReleaseMachine.Op Unit}
    (step : ∀ args s t, RepresentsCode env ctx args s t →
      Option.Rel (RepresentsCode env ctx args) ((body s).eval env) ((op t).map Prod.snd)) :
    Correct env ctx (lastStep body) op := by
  intro args s t h
  have result := finish args _ _ (step args s {t with code := args} {h with code := rfl})
  cases args <;> exact result

end RegScript.NanoBase.Symbolic.Frame
