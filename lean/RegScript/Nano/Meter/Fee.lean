import RegScript.Nano.Control.ControlBranch

namespace RegScript.NanoBase.ControlBranch

/-- A physical fee program with a verified evaluator on the same pins. -/
structure Fee (m : Nat) where
  charge : Nat → Checked m

namespace Fee

instance : CoeFun (Fee m) (fun _ => Nat → Body m) := ⟨fun fee n => (fee.charge n).body ()⟩

instance : Coe (Nat → Body m) (Fee m) :=
  ⟨fun body => ⟨fun n => { body := fun _ => body n, evaluate := run (body n), correct := fun _ => rfl }⟩⟩

/-- Keep the scalar fee body available for lowering and metering proofs. -/
def plan (fee : Fee m) (n : Nat) : Plan m :=
  let charge := fee.charge n
  .checked {
    body := charge.body
    evaluate := run (charge.body ())
    correct := fun _ => rfl
    regions := charge.regions
    outside := by
      intro rs h f g ran
      exact charge.outside rs h f g ((charge.correct f) ▸ ran) }

private def checkedPlan (fee : Fee m) (n : Nat) : Plan m := .checked (fee.charge n)

@[csimp] private theorem plan_checked : @plan = @checkedPlan := by
  funext m fee n
  have eq := funext (fee.charge n).correct
  simp only [plan, checkedPlan, eq]

@[simp] theorem eval_plan (fee : Fee m) (n : Nat) (f : Frame m) :
    eval (fee.plan n) f = run (fee n) f := rfl

end Fee
end RegScript.NanoBase.ControlBranch
