import RegScript.CSource.Public.Input

namespace RegScript.CSource.Public
open PooledEntry
open ReleasePublic RestrictedC.Verifier.Walk

/-- Replace requests with their results, retaining unsupported execution
as none. In particular, a stuck wrapper cannot prove rejection. -/
def Execution.answer (reply : Call → Option (Bool × Receipt)) : Execution Exit → Option Exit
  | .stuck => none
  | .done result => some result
  | .call request resume =>
    match reply request with
    | none => none
    | some (ok,r) => (resume ok r).answer reply

theorem standalone_entry (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (out : Option Receipt) (scope : standaloneScope items) :
    let result := standaloneEntry body auth finish items
    (run .standalone importedVerify ⟨items.length,0⟩ none out).answer
        (verifyInput body auth finish items) =
      some ⟨result.2, none, written out result.1, false⟩ := by
  rw [standalone_source, Execution.answer]
  rw [verify_standalone body auth finish items out scope]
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
    rw [verify_pooled]
    unfold pooledEntry
    cases unpack items (some physical) with
    | none => rfl
    | some e =>
      cases reply : PooledEntry.verifyInput e n (services body auth finish) <;>
        simp only [PooledEntry.pooled, reply] <;> rfl

end RegScript.CSource.Public
