import RegScript.CSource.Declared.Run
import RegScript.CSource.Witness.Authenticate
import RegScript.CSource.Public.Suffix

namespace RegScript.CSource.Declared
open Witness.Check PooledEntry

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open ReleasePublic

private theorem routines (s : Locals) (auth : Auth) (tag : isDeclared s.control = true) :
    test s auth driver.routines = some false := by
  obtain ⟨n,p,c,a,m,t,d⟩ := s
  cases c with
  | nil => contradiction
  | cons b tail =>
    simp [isDeclared] at tag
    subst b
    rfl

def funded (e : Input) (wire : Nat) (frame : Public.Frame) : Next :=
  match frame.balance.elim (rawBudget e) some with
  | none => .returned (response frame none)
  | some ticks => .finish driver.epilogue ⟨(arrange e).length,wire⟩ frame
      ((atEntry e.decoded.length ticks).map (e,·))

theorem funded_answer (body : ReceiptBody) (finish : Bool) (e : Input)
    (wire : Nat) (frame : Public.Frame) :
    (funded e wire frame).answer body finish =
      some (response frame (Public.afterAuth body finish e frame.balance)) := by
  rw [funded,Public.afterAuth_eq]
  cases frame.balance.elim (rawBudget e) some with
  | none => rfl
  | some ticks =>
    rw [Next.answer,complete_eq,Option.bind_some]
    cases atEntry e.decoded.length ticks <;> rfl

/-- Interpret the remaining statements of an authenticated declared
leaf. The service contract receives the stream loaded by the machine
initializer and the decoded bytes passed to run_deque_program. -/
theorem run_eq (auth : Auth)
    (e : Input) (wire : Nat) (frame : Public.Frame)
    (wireLength : e.transmittedLength = (frame.balance.map fun _ => wire).getD e.decoded.length)
    (bound : Public.sizeOK e) (expanded : e.decoded.length ≤ 16 * e.physical)
    (tag : isDeclared e.control = true) :
    let s : Locals := ⟨(arrange e).length,e.decoded,e.control,e.annex,e.physical,frame.balance,some true⟩
    run plan.rest auth (arrange e) wire frame s = some (funded e wire frame) := by
  intro s
  have stream : item (arrange e) driver.stream = some e.stream := by rfl
  have branch : test s auth driver.declared = some true := by rfl
  have supplied : fund driver.fund auth s = some (frame.balance.elim (rawBudget e) some) := by
    rw [funding_eq]
    dsimp only [s]
    cases frame.balance with
    | none => exact Reserve.single_eq e bound.1 bound.2 expanded
    | some => rfl
  have debit (n : UInt32) : invoke driver.invoke s e.stream wire n =
      some ((atEntry e.decoded.length n).map (e,·)) := by
    rw [invoke_eq _ _ _ _ bound.2]
    dsimp only [s]
    rw [← wireLength]
  rw [run, show decode plan.rest = some driver from (Option.some_get decoded).symm,
    funded]
  simp only [bind, Option.bind_some, stream, routines s auth tag, branch, guard, if_true, pure,
    supplied, debit]
  cases frame.balance.elim (rawBudget e) some <;> rfl

end RegScript.CSource.Declared
