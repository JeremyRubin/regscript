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

/-- Compare the generator projection with the Clang import for the
entire composed entry, keeping all service replies arbitrary. -/
theorem driver_round_trip (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    let projected := verifyInput (RestrictedC.Verifier.Walk.verifyInput.tree false) body auth finish items
    let imported := verifyInput Witness.source body auth finish items
    let raw := Parameters.mk items.length 0
    let pool := Parameters.mk items.length physical
    (run .standalone (rsVerify.tree false) raw none out).answer projected =
      (run .standalone importedVerify raw none out).answer imported ∧
    (run .pooled (rsVerifyPooled.tree false) pool ticks out).answer projected =
      (run .pooled importedPooled pool ticks out).answer imported := by
  rw [Witness.source_eq, rs_verify_source, rs_verify_pooled_source]
  exact ⟨rfl,rfl⟩

theorem standalone_entry (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (out : Option Receipt) (scope : standaloneScope items) :
    let result := standaloneEntry body auth finish items
    (run .standalone importedVerify ⟨items.length,0⟩ none out).answer
        (verifyInput Witness.source body auth finish items) =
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
        (verifyInput Witness.source body auth finish items) =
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
