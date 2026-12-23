import RegScript.Nano.Transaction.Trace
import RegScript.Nano.Mounted.Timelock

namespace RegScript.NanoBase.WalkTransaction
open ReleaseMachine CandidateProbe OperandFrame VM

private theorem finish (p : Option (Unit × State)) :
    (do let (_,t) ← p;guard t.code.isEmpty;pure t)=(p.bind (fun v => if v.2.code=[] then some v.2 else none)) := by
  cases p with
  | none => rfl
  | some q => cases q with | mk u t => cases h : t.code <;> simp [h,guard]

/-- Translate a successful metered transition back to a release atom
only after its complete operand frame has been consumed. -/
theorem framedExecution {left : Option α} {r : α → Unit × State → Prop} {out : α → State → Prop}
    (host : ReleaseMachine.Host) (os : List Nat) (pc : Nat) (h : UInt8) (args : Bytes) (st : State)
    (related : Option.Rel r left (execute host os pc h {st with code:=args}))
    (step : ∀ g v,execute host os pc h {st with code:=args}=some v → r g v →
      v.2.code=[] ∧ out g v.2) :
    Option.Rel out left (ordinary host os pc h args st) := by
  change Option.Rel out left (do let (_,t) ← (execute host os pc h) {st with code:=args};guard t.code.isEmpty;pure t)
  rw [finish]
  generalize ran : execute host os pc h {st with code:=args}=res at related ⊢
  cases related with
  | none => exact .none
  | some q =>
    obtain ⟨empty,rep⟩ := step _ _ ran q
    simp only [Option.bind_some,empty,if_true];exact .some rep

end RegScript.NanoBase.WalkTransaction
