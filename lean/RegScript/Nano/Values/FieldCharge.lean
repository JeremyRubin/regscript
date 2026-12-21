import RegScript.Nano.Values.FieldWorkspace

namespace RegScript.NanoBase.MountedTrace
open PresentedExecution ControlBranch

private abbrev cs := RawSpend.cells

theorem fieldCharge (i : Input s extra) (safe : BorrowedSafe i) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (fuel : Nat) (bound : fuel<2^32) :
    Option.Rel (fun g t => holds i refs os g t ∧ MeterViews.Stable s 64 cs (workspace extra) f g)
      (run ((PresentedExecution.ports s cs extra).fee fuel) f) (WalkMeter.chargeState st fuel 0) := by
  let p := PresentedWalk.costPlan s 64 cs (workspace extra) fuel 0
  have paid := charge i safe refs os f st old fuel 0 bound
  change Option.Rel _ (eval p f) _ at paid
  change Option.Rel _ (run (lower p) f) _
  rw [correct]
  generalize model : WalkMeter.chargeState st fuel 0 = target at paid ⊢
  cases done_ : eval p f with
  | none =>
    rw [done_] at paid
    cases paid;exact .none
  | some g =>
    rw [done_] at paid
    cases paid with
    | some pair => exact .some ⟨pair.1,MeterViews.stable s 64 cs (workspace extra) fuel 0 f g done_⟩

theorem fieldBind {x : Option α} {y : Option β} (left : α → Option γ) (right : β → Option δ)
    (step : Option.Rel r x y) (next : ∀ a b,y=some b → r a b → Option.Rel t (left a) (right b)) :
    Option.Rel t (x.bind left) (y.bind right) := by
  cases step with | none => exact .none | some h => exact next _ _ rfl h

end RegScript.NanoBase.MountedTrace
