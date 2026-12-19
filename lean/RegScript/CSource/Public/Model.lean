import RegScript.CSource.Public.Entries
import RegScript.CSourceVerifierEntry

namespace RegScript.CSource.Public
open PooledEntry
open ReleasePublic RestrictedC.Verifier.Walk

/-- Replace requests with their results, retaining unsupported execution
as none. In particular, a stuck wrapper cannot prove rejection. -/
def Execution.answer (reply : Call → Bool × Receipt) : Execution Exit → Option Exit
  | .stuck => none
  | .done result => some result
  | .call request resume =>
    let (ok,r) := reply request
    (resume ok r).answer reply

/-- Contract of verify_input for the declared leaf with backed arguments.
Standalone admission selects the one-input reservation. On the pooled
path verify_input returns a receipt, leaving the caller's balance store
and publication of the result to the wrapper. -/
def verifyInput (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (request : Call) : Bool × Receipt :=
  if request.count ≠ items.length then (false,{}) else
  match request.balance with
  | none =>
    let (result,ok) := standaloneEntry body auth finish items
    (ok,result)
  | some ticks =>
    match unpack items (some request.physical) with
    | none => (false,{})
    | some e =>
      match PooledEntry.verifyInput e ticks (services body auth finish) with
      | none => (false,{})
      | some r => (true,r)

theorem standalone_entry (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (out : Option Receipt) :
    let result := standaloneEntry body auth finish items
    (run .standalone importedVerify ⟨items.length,0⟩ none out).answer
        (verifyInput body auth finish items) =
      some ⟨result.2, none, written out result.1, false⟩ := by
  rw [standalone_source, Execution.answer]
  simp only [verifyInput, ne_eq, not_true_eq_false, if_false]
  rfl

/-- This comparison retains the presence of each optional caller
pointer. In particular, missing ticks reject without an output balance. -/
theorem pooled_entry (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    let result := pooledEntry body auth finish items physical ticks
    (run .pooled importedPooled ⟨items.length,physical⟩ ticks out).answer
        (verifyInput body auth finish items) =
      some ⟨result.ok, ticks.map (fun _ => result.balance), written out result.result, ticks.isNone⟩ := by
  cases ticks with
  | none => rw [missing_source]; rfl
  | some n =>
    rw [pooled_source, Execution.answer]
    simp only [verifyInput, ne_eq, not_true_eq_false, if_false, pooledEntry]
    cases unpack items (some physical) with
    | none => rfl
    | some e =>
      simp only [PooledEntry.pooled]
      cases PooledEntry.verifyInput e n (services body auth finish) <;> rfl

end RegScript.CSource.Public
