import RegScript.Nano.Symbolic.Write

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def three (body : UInt8 → UInt8 → UInt8 → State → Paths State)
    (args : Bytes) (s : State) : Paths State :=
  match args with
  | [a,b,c] => body a b c s
  | _ => .reject

private theorem finish (rest : Bytes) (p : Paths State)
    (q : Option (Unit × ReleaseMachine.State))
    (h : Option.Rel (RepresentsCode env ctx rest) (p.eval env) (q.map Prod.snd)) :
    Option.Rel (Represents env ctx) (if rest.isEmpty then p.eval env else none)
      (do
        let (_, next) ← q
        guard next.code.isEmpty
        return next) := by
  cases q with
  | none =>
    generalize p.eval env = x at h ⊢
    cases h
    split <;> exact .none
  | some pair =>
    obtain ⟨_,u⟩ := pair
    simp only [Option.map_some] at h
    generalize p.eval env = x at h ⊢
    cases h with
    | some hu =>
      simp only [bind, Option.bind_some, hu.code]
      cases rest with
      | nil => exact .some hu
      | cons => exact .none

theorem three_eq (body : UInt8 → UInt8 → UInt8 → State → Paths State)
    (op : UInt8 → UInt8 → UInt8 → ReleaseMachine.Op Unit)
    (ok : ∀ a b c rest s t, RepresentsCode env ctx rest s t →
      Option.Rel (RepresentsCode env ctx rest) ((body a b c s).eval env)
        ((op a b c t).map Prod.snd))
    (args : Bytes) {s : State} {t : ReleaseMachine.State} (h : Represents env ctx s t) :
    Option.Rel (Represents env ctx) ((three body args s).eval env)
      (do
        let (_, next) ← (do
          let a ← ReleaseMachine.codeByte
          let b ← ReleaseMachine.codeByte
          let c ← ReleaseMachine.codeByte
          op a b c).run {t with code := args}
        guard next.code.isEmpty
        return next) := by
  match args with
  | [] | [_] | [_,_] => exact .none
  | a::b::c::rest =>
    have result := finish rest _ _ (ok a b c rest s {t with code := rest} {h with code := rfl})
    cases rest <;> exact result

end RegScript.NanoBase.Symbolic.Frame
