import RegScript.CSource.Public.Branch
import RegScript.CSource.Public.Entries

namespace RegScript.CSource.Public
open PooledEntry

open ReleasePublic
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
open Witness (start source spans cleared)

private def backing (items : List Bytes) : List Witness.Span :=
  items.map fun b => ⟨b.length,true⟩

private theorem layout {items : List Bytes} {t : Option Nat} {e : Input}
    (ok : unpack items t = some e) :
    backing items = spans e ∧ e.transmittedLength = t.getD e.decoded.length := by
  unfold unpack at ok
  split at ok <;> cases ok <;> exact ⟨rfl,rfl⟩

private theorem bad_count {items : List Bytes} {t : Option Nat} (bad : unpack items t = none) :
    ¬(items.length = 3 ∨ items.length = 4) := by
  rcases items with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨x,tail⟩⟩⟩⟩⟩ <;> first | contradiction | simp

private def response (s : Frame) : Option Receipt → Bool × Receipt
  | none => (false,s.output.getD {})
  | some r => (true,r)

/-- The continuation consumes the physical count and the state of the
actual imported prefix. The rest of the declared branch is modeled. -/
private def executeInput (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    Option (Bool × Receipt) :=
  match start source (backing items) physical ticks out with
  | .done (.returned ok s) => some (ok,s.output.getD {})
  | .done (.sized total s rest) => do
    let e ← unpack items (s.balance.map fun _ => physical)
    let result ← authenticate body auth finish rest items e total s.balance
    return response s result
  | _ => none

/-- Result pointers are disjoint. The local receipt may start with
arbitrary contents since the callee initializes it before reading. -/
def verifyInput (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (request : Call) : Option (Bool × Receipt) :=
  if request.count ≠ items.length then none else
  let run := executeInput body auth finish items request.physical request.balance
  match request.destination with
  | .null => run none
  | .result => run request.output
  | .receipt => run (some {})
  | _ => none

private theorem execute_bad (body : ReceiptBody) (auth : Auth) (finish : Bool)
    {items : List Bytes} {t : Option Nat} (physical : Nat) (ticks : Option UInt32)
    (out : Option Receipt) (bad : unpack items t = none) :
    executeInput body auth finish items physical ticks out = some (false,{}) := by
  rw [executeInput, Witness.start_eq]
  have count : ¬((backing items).length = 3 ∨ (backing items).length = 4) := by
    simpa [backing] using bad_count bad
  simp only [count, false_and, if_false]
  cases out <;> rfl

private theorem execute_sized (body : ReceiptBody) (auth : Auth) (finish : Bool)
    {items : List Bytes} {e : Input} (physical : Nat) (ticks : Option UInt32) (out : Option Receipt)
    (found : unpack items (ticks.map fun _ => physical) = some e)
    (standalone : ticks = none → physical = 0) (scope : ticks = none → standaloneScope items) :
    executeInput body auth finish items physical ticks out =
      some (response (cleared ticks out)
        (if sizeOK e then afterSizing body auth finish e e.physical ticks else none)) := by
  obtain ⟨shape,len⟩ := layout found
  rw [executeInput, shape]
  have head : start source (spans e) physical ticks out =
      .done (if sizeOK e then .sized e.physical (cleared ticks out) Witness.program.rest
        else .returned false (cleared ticks out)) := by
    cases ticks with
    | none =>
      rw [standalone rfl]
      exact Witness.standalone_prefix e len out
    | some n =>
      change e.transmittedLength = physical at len
      rw [← len]
      exact Witness.pooled_prefix e n out
  rw [head]
  by_cases sizes : sizeOK e
  · simp only [if_pos sizes, show (cleared ticks out).balance = ticks from rfl, found,
      bind, Option.bind_some, authenticate_eq body auth finish found sizes.1 scope]
    rfl
  simp only [if_neg sizes]
  rfl

theorem verify_standalone (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (out : Option Receipt) (scope : standaloneScope items) :
    let result := standaloneEntry body auth finish items
    verifyInput body auth finish items
      ⟨items.length,0,none,if out.isSome then .result else .null,out⟩ =
        some (result.2,result.1) := by
  have call : verifyInput body auth finish items
      ⟨items.length,0,none,if out.isSome then .result else .null,out⟩ =
      executeInput body auth finish items 0 none out := by
    cases out <;> simp [verifyInput]
  rw [call]
  cases found : unpack items none with
  | none =>
    rw [execute_bad body auth finish _ _ _ found, standaloneEntry, found]
  | some e =>
    rw [execute_sized body auth finish 0 none out found (fun _ => rfl) (fun _ => scope),
      ← after_standalone body auth finish found]
    cases (if sizeOK e then afterSizing body auth finish e e.physical none else none) <;>
      cases out <;> rfl

theorem verify_pooled (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (physical : Nat) (n : UInt32) (out : Option Receipt) :
    let result := pooledEntry body auth finish items physical (some n)
    verifyInput body auth finish items ⟨items.length,physical,some n,.receipt,out⟩ =
      some (result.ok,result.result) := by
  simp only [verifyInput, ne_eq, not_true_eq_false, if_false, pooledEntry]
  cases found : unpack items (some physical) with
  | none => exact execute_bad body auth finish _ _ _ found
  | some e =>
    rw [execute_sized body auth finish physical (some n) (some {}) found (by simp) (by simp),
      after_pooled]
    simp only [PooledEntry.pooled]
    cases PooledEntry.verifyInput e n (services body auth finish) <;> rfl


end RegScript.CSource.Public
