import RegScript.CSource.Walk.Start

namespace RegScript.CSource.Walk
open Driver (Status)

/-- Keep a failed helper distinct from the C status INVALID. Even a
rejecting execution must return a machine state from each call. -/
def advance (step : σ → Option (Status × σ)) (input : Option σ) : Status × Option σ :=
  match input.bind step with
  | none => (.invalid,none)
  | some (tag,t) => (tag,some t)

theorem advance_some {step : σ → Option (Status × σ)} {s tag t}
    (h : step s = some (tag,t)) : advance step (some s) = (tag,some t) := by
  simp [advance,h]

def Returned (step : σ → Option (Status × σ)) (s : σ) (out : Status × σ) : Prop :=
  Driver.Runs driver (advance step) (some s) (out.1,some out.2)

theorem missing {step : σ → Option (Status × σ)} {s out} (h : step s = none) :
    ¬Returned step s out := by
  unfold Returned
  rw [driver_code]
  intro ran
  cases ran with
  | stop act _ => simp [advance,h] at act
  | again act more _ =>
    simp [advance,h] at act
    rw [← act.1] at more
    contradiction

end RegScript.CSource.Walk
