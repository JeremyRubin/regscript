import RegScript.CSource.Declared.Agreement

namespace RegScript.CSource.Public
open PooledEntry

open ReleasePublic RestrictedC.Verifier.Walk Witness.Check

/-- Only standalone verification can select a legacy driver. Leave
malformed lists and unrecognized versions in scope for rejection. -/
def standaloneScope (items : List Bytes) :=
  ∀ e, unpack items none = some e →
    e.control.head? ≠ some 0xe9 ∧ e.control.head? ≠ some 0xf7

private theorem expansion (e : Input) (raw : e.transmittedLength = e.decoded.length) :
    e.decoded.length ≤ 16 * e.physical := by
  rw [← Witness.measure_eq]
  simp [Witness.spans, Witness.measure, Witness.used, Witness.itemBytes, raw]
  omega

private theorem declared_ok (c : Buffer) (yes : isDeclared c = true) :
    c.head?.any recognized = true := by
  simp only [isDeclared, beq_iff_eq] at yes
  rw [yes]
  rfl

private theorem legacy (c : Buffer) (no : isDeclared c = false)
    (scope : c.head? ≠ some 0xe9 ∧ c.head? ≠ some 0xf7) :
    c.head?.any recognized = false := by
  cases c with
  | nil => rfl
  | cons b tail =>
    simp [isDeclared] at no
    simp at scope
    simp [recognized, scope.1, scope.2, no]

private theorem permitted (e : Input) (auth : Auth) (ticks : Option UInt32)
    (raw : ticks = none → e.transmittedLength = e.decoded.length)
    (scope : ticks = none → e.control.head? ≠ some 0xe9 ∧ e.control.head? ≠ some 0xf7) :
    allowed auth e e.physical ticks =
      (controls e e.physical (ticks.getD 0) && auth e.decoded e.control e.annex) := by
  have head : (e.control.head? == some 0xdb) = isDeclared e.control := rfl
  cases d : isDeclared e.control with
  | false =>
    cases ticks with
    | none =>
      simp [allowed, controls, validControl, head, d, legacy _ d (scope rfl)]
    | some n => simp [allowed, controls, withinBudget, head, d]
  | true =>
    have known := declared_ok _ d
    cases ticks with
    | none =>
      have fits := expansion e (raw rfl)
      simp [allowed, controls, validControl, head, d, known, withinBudget, entryRules, fits,
        Compute.blockLimit, Bool.and_assoc]
      rfl
    | some n =>
      simp [allowed, controls, validControl, head, d, known, withinBudget, entryRules,
        Compute.blockLimit, Bool.and_assoc]
      rfl

/-- Pass the result of the actual span loads and callback to the
remaining C statements. A legacy selection has no declared semantics. -/
def authenticate (auth : Auth)
    (rest : List Tree) (items : List Bytes) (wire physical : Nat)
    (frame : Frame) : Option Declared.Next := do
  match ← Witness.Check.run rest auth items physical frame.balance with
  | .rejected => return .returned (Declared.response frame none)
  | .accepted d code ctl opt next =>
    Declared.run next auth items wire frame
      ⟨items.length,code,ctl,opt,physical,frame.balance,some d⟩

def checked (e : Input) (auth : Auth) (wire : Nat) (frame : Frame) : Declared.Next :=
  if controls e e.physical (frame.balance.getD 0) && auth e.decoded e.control e.annex then
    Declared.funded e wire frame
  else .returned (Declared.response frame none)

theorem checked_answer (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (e : Input) (wire : Nat) (frame : Frame) :
    (checked e auth wire frame).answer body finish =
      some (Declared.response frame (afterSizing body auth finish e e.physical frame.balance)) := by
  cases ctrl : controls e e.physical (frame.balance.getD 0) <;>
    cases ok : auth e.decoded e.control e.annex <;>
    simp [checked,afterSizing,ctrl,ok,guard,Declared.funded_answer] <;> rfl

theorem authenticate_eq (auth : Auth)
    {items : List Bytes} {e : Input} {wire : Nat} (frame : Frame)
    (found : unpack items (frame.balance.map fun _ => wire) = some e)
    (bound : sizeOK e) (scope : frame.balance = none → standaloneScope items) :
    authenticate auth Witness.program.rest items wire e.physical frame =
      some (checked e auth wire frame) := by
  have layout : items = arrange e ∧ e.transmittedLength =
      (frame.balance.map fun _ => wire).getD e.decoded.length := by
    unfold unpack at found
    split at found <;> cases found <;> exact ⟨rfl,rfl⟩
  have checks := permitted e auth frame.balance
    (fun h => by simpa [h] using layout.2)
    (fun h => scope h e (by simpa [h] using found))
  rw [authenticate, layout.1, run_eq _ _ _ _ bound.1, checks]
  by_cases ok : controls e e.physical (frame.balance.getD 0) = true
  · have d : isDeclared e.control = true := by
      simp only [controls, Bool.and_eq_true] at ok
      exact ok.1.1.2
    have expanded : e.decoded.length ≤ 16 * e.physical := by
      simp only [controls, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ok.2
    simp only [ok, Bool.true_and, d, checked, bind, pure, Option.bind_some]
    cases auth e.decoded e.control e.annex with
    | false => rfl
    | true => exact Declared.run_eq auth e wire frame layout.2 bound expanded d
  simp [ok, checked]

end RegScript.CSource.Public
