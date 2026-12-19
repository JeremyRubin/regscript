import RegScript.CSource.Public.Model
import RegScript.CSourceReleaseVerifier

namespace RegScript.CSource.Public
open PooledEntry
open ReleasePublic RestrictedC.Verifier.Walk

/-- The public C wrappers are interpreted. The inner verify_input
contract uses the current physical machine for the declared leaf. -/
theorem imported_pooled (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (host : ReleaseMachine.Host) (auth : Auth) (finish : Bool) (items : List Bytes)
    (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    let result := ReleasePublic.pooled ReleaseInterpreter.run host auth finish items physical ticks
    (run .pooled importedPooled ⟨items.length,physical⟩ ticks out).answer
        (verifyInput (ReleaseVerifier.body env host) auth finish items) =
      some ⟨result.ok, ticks.map (fun _ => result.balance), written out result.result, ticks.isNone⟩ := by
  rw [pooled_entry, ← ReleaseVerifier.pooled_eq env available]
  rfl

theorem imported_standalone (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (host : ReleaseMachine.Host) (auth : Auth) (finish : Bool) (items : List Bytes)
    (out : Option Receipt) :
    let result := standalone budget ReleaseInterpreter.run host auth finish items
    (run .standalone importedVerify ⟨items.length,0⟩ none out).answer
        (verifyInput (ReleaseVerifier.body env host) auth finish items) =
      some ⟨result.2, none, written out result.1, false⟩ := by
  rw [standalone_entry, ← ReleaseVerifier.standalone_eq env available]
  rfl

end RegScript.CSource.Public
