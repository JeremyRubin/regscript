import RegScript.CSource.Public.Model

namespace RegScript.CSource.Public
open PooledEntry ReleasePublic RestrictedC.Verifier.Walk

/-- A host requesting both stores observes an actual exit, balance
and receipt. Unsupported execution or a missing output is distinct
from a false result with cleared counters. -/
def observe (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (physical : Nat) (ticks : UInt32) : Option Observation := do
  let exit ← (run .pooled importedPooled ⟨items.length,physical⟩ (some ticks) (some {})).answer
    (verifyInput Witness.source body auth finish items)
  return ⟨exit.ok,← exit.balance,← exit.output⟩

theorem observe_eq (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (physical : Nat) (ticks : UInt32) :
    observe body auth finish items physical ticks =
      some (pooledEntry body auth finish items physical (some ticks)) := by
  rw [observe, pooled_entry]
  rfl

/-- Extract the host observation by proof of presence, including when
execution rejects. Authentication is complete before the host calls and
the host supplies the finish reply. -/
def published (body : ReceiptBody) (finish : Bool) (items : List Bytes) (physical : Nat) (ticks : UInt32) :
    Observation :=
  (observe body (fun _ _ _ => true) finish items physical ticks).get (by rw [observe_eq]; rfl)

theorem published_eq (body : ReceiptBody) (finish : Bool) (items : List Bytes) (physical : Nat) (ticks : UInt32) :
    published body finish items physical ticks =
      pooledEntry body (fun _ _ _ => true) finish items physical (some ticks) := by
  unfold published
  simp only [observe_eq, Option.get_some]

end RegScript.CSource.Public
