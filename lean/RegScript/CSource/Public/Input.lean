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

/-- Start with the actual witness items. Each stage consumes the
remaining imported statements. Only the proofs use unpack. -/
def prepare (tree : Tree) (auth : Auth)
    (items : List Bytes) (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    Option Declared.Next :=
  match start tree (backing items) physical ticks out with
  | .done (.returned ok s) => some (.returned ok s)
  | .done (.sized total s rest) => authenticate auth rest items physical total s
  | _ => none

/-- Result pointers are disjoint. The local receipt may start with
arbitrary contents since the callee initializes it before reading. -/
def dispatch (tree : Tree) (auth : Auth) (items : List Bytes) (request : Call) : Option Declared.Next :=
  if request.count ≠ items.length then none else
  let run := prepare tree auth items request.physical request.balance
  match request.destination with
  | .null => run none
  | .result => run request.output
  | .receipt => run (some {})
  | _ => none

def verifyInput (tree : Tree) (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (request : Call) : Option (Bool × Receipt) :=
  (dispatch tree auth items request).bind (Declared.Next.answer body finish)

theorem prepare_bad (auth : Auth)
    {items : List Bytes} {t : Option Nat} (physical : Nat) (ticks : Option UInt32)
    (out : Option Receipt) (bad : unpack items t = none) :
    prepare source auth items physical ticks out = some (.returned false (cleared ticks out)) := by
  rw [prepare, Witness.start_eq]
  have count : ¬((backing items).length = 3 ∨ (backing items).length = 4) := by
    simpa [backing] using bad_count bad
  simp only [count, false_and, if_false]

theorem prepare_sized (auth : Auth)
    {items : List Bytes} {e : Input} (physical : Nat) (ticks : Option UInt32) (out : Option Receipt)
    (found : unpack items (ticks.map fun _ => physical) = some e)
    (standalone : ticks = none → physical = 0) (scope : ticks = none → standaloneScope items) :
    prepare source auth items physical ticks out =
      some (if sizeOK e then checked e auth physical (cleared ticks out)
        else .returned false (cleared ticks out)) := by
  obtain ⟨shape,len⟩ := layout found
  rw [prepare, shape]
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
  · simp only [if_pos sizes]
    exact authenticate_eq auth (cleared ticks out) found sizes scope
  simp only [if_neg sizes]

private theorem answer_sized (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (e : Input) (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    Declared.Next.answer body finish
        (if sizeOK e then checked e auth physical (cleared ticks out) else .returned false (cleared ticks out)) =
      some (Declared.response (cleared ticks out)
        (if sizeOK e then afterSizing body auth finish e e.physical ticks else none)) := by
  split
  · exact checked_answer body auth finish e physical (cleared ticks out)
  · cases out <;> rfl

theorem verify_standalone (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (out : Option Receipt) (scope : standaloneScope items) :
    let result := standaloneEntry body auth finish items
    verifyInput source body auth finish items
      ⟨items.length,0,none,if out.isSome then .result else .null,out⟩ =
        some (result.2,result.1) := by
  have call : dispatch source auth items
      ⟨items.length,0,none,if out.isSome then .result else .null,out⟩ =
      prepare source auth items 0 none out := by
    cases out <;> simp [dispatch]
  rw [verifyInput,call]
  cases found : unpack items none with
  | none =>
    rw [prepare_bad auth _ _ _ found, standaloneEntry, found]
    cases out <;> rfl
  | some e =>
    rw [prepare_sized auth 0 none out found (fun _ => rfl) (fun _ => scope),
      Option.bind_some,answer_sized,
      ← after_standalone body auth finish found]
    cases (if sizeOK e then afterSizing body auth finish e e.physical none else none) <;>
      cases out <;> rfl

theorem verify_pooled (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (items : List Bytes) (physical : Nat) (n : UInt32) (out : Option Receipt) :
    let result := pooledEntry body auth finish items physical (some n)
    verifyInput source body auth finish items ⟨items.length,physical,some n,.receipt,out⟩ =
      some (result.ok,result.result) := by
  simp only [verifyInput, dispatch, ne_eq, not_true_eq_false, if_false, pooledEntry]
  cases found : unpack items (some physical) with
  | none => rw [prepare_bad auth _ _ _ found]; rfl
  | some e =>
    rw [prepare_sized auth physical (some n) (some {}) found (by simp) (by simp),
      Option.bind_some,answer_sized,
      after_pooled]
    simp only [PooledEntry.pooled]
    cases PooledEntry.verifyInput e n (services body auth finish) <;> rfl


end RegScript.CSource.Public
