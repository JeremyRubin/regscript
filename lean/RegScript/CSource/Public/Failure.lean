import RegScript.CSource.Public.Code
import RegScript.CSource.Public.Respond

namespace RegScript.CSource.Public
open PooledEntry ReleasePublic
open Workspace (Allocator Cleanup Result Store)
open BatchCursor (Request)
open DeclaredWorkspace (Workspace)

/-- A request is visible only after input admission, authentication,
funding and entry debit. In pooled mode the caller must supply ticks. -/
def failedRequest (m : Machine) (w : Workspace) (auth : Auth) (items : List Bytes)
    (physical : Nat) (ticks : Option UInt32) : Option Request := do
  let e ← unpack items (ticks.map fun _ => physical)
  guard (sizeOK e)
  guard (controls e e.physical (ticks.getD 0) && auth e.decoded e.control e.annex)
  fundedRequest m w e ticks

theorem prepare_respond (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes slots : Nat) (prior : Bool) (auth : Auth) (items : List Bytes)
    (physical : Nat) (ticks : Option UInt32) (out : Option Receipt)
    (standalone : ticks = none → physical = 0) (scope : ticks = none → standaloneScope items) :
    let plan := prepare Witness.source auth items physical ticks out
    plan.bind (respond a c m w bytes (Workspace.finalFields prior slots)) =
      observed slots (failedRequest m w auth items physical ticks)
        (plan.bind (Declared.Next.answer m.receipts true)) := by
  dsimp only
  cases found : unpack items (ticks.map fun _ => physical) with
  | none =>
    rw [prepare_bad auth _ _ _ found,failedRequest,found]
    cases prior <;> rfl
  | some e =>
    rw [prepare_sized auth _ _ _ found standalone scope,failedRequest,found]
    simp only [bind,guard,Option.bind_some]
    by_cases size : sizeOK e
    · have balance : (Witness.cleared ticks out).balance = ticks := rfl
      simp only [if_pos size,checked,balance,pure,Option.bind_some]
      split
      · exact respond_funded a c m w bytes slots prior e physical ticks out size
      · cases prior <;> rfl
    · rw [if_neg size,if_neg size]
      cases prior <;> rfl

/-- Carry back the callee's workspace fields across the single call
of either imported public function. Reject unsupported continuations. -/
def resume (fields : Store) (reply : Call → Option (Result (Bool × Receipt))) :
    Execution Exit → Option (Result Exit)
  | .stuck => none
  | .done result => some ⟨result,Workspace.enter fields result.clearedError,[]⟩
  | .call request next => do
    let r ← reply request
    let .done result := next r.value.1 r.value.2 | none
    return ⟨result,Workspace.enter r.fields result.clearedError,r.trace⟩

noncomputable def verifyWithMemory (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes : Nat) (fields : Store) (auth : Auth) (items : List Bytes) :
    Execution Exit → Option (Result Exit) :=
  resume fields fun request =>
    (dispatch inputCode.val auth items request).bind (respond a c m w bytes fields)

end RegScript.CSource.Public
