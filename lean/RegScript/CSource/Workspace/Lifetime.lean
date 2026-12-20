import RegScript.CSource.Workspace.BankError
import RegScript.CSource.Workspace.Finish
import RegScript.CSource.Workspace.Resident

namespace RegScript.CSource.Workspace

/-- A null constructor prevents the host from calling the verifier.
A verifier rejection is a completed call. Unsupported evaluations
remain none. -/
inductive Outcome (α : Type) where
  | unavailable
  | completed (result : α) (error : Value) (events : List Event)

/-- Read the error from the fields left by the caller, then destroy
the object. A failed constructor skips the call and both operations. -/
def withMemory {α : Type} (a : Allocator) (pre : UInt64) (s : Storage) (c : Cleanup)
    (go : DeclaredWorkspace.Workspace → Nat → Store → Option (Result α)) :
    Option (Outcome α) := do
  let .returned ptr st ← create a pre | none
  match ptr with
  | .null => return .unavailable
  | .base bytes =>
    let w ← resident s st.fields
    let result ← go w bytes st.fields
    let status ← query a c bytes result.fields
    let freed ← destroy a c ptr
    return .completed result.value status.value (result.trace ++ status.trace ++ freed)
  | _ => none

def expected {α : Type} (a : Allocator) (n : Nat) (result : α) (failed : Bool) : Outcome α :=
  if n > 1000 then .unavailable
  else
    let bytes := a.header + (15 + n) * 520
    if a.malloc bytes then .completed result (.num failed.toNat) [.release (.base bytes)]
    else .unavailable

def finalFields (failed : Bool) (slots : Nat) : Store :=
  if failed then allocationError (initialFields slots) else initialFields slots

theorem bankError_finish (a : Allocator) (c : Cleanup) (bytes slots : Nat) :
    let fields := allocationError (initialFields slots)
    finish a c bytes fields = some ⟨.num 0,fields,[]⟩ := by
  intro fields
  rw [finish,finish_recovered]
  rfl

private theorem status_eq (a : Allocator) (c : Cleanup) (bytes slots : Nat) (failed : Bool) :
    query a c bytes (finalFields failed slots) =
      some ⟨.num failed.toNat,finalFields failed slots,[]⟩ := by
  cases failed
  · exact resident_error a c bytes slots
  · exact query_eq a c bytes (initialFields slots) 1

theorem withMemory_eq {α : Type} {a : Allocator} (fits : a.fits) (pre : UInt64)
    (s : Storage) (c : Cleanup)
    (go : DeclaredWorkspace.Workspace → Nat → Store → Option (Result α))
    (result : α) (failed : Bool)
    (run : ∀ bytes, pre.toNat ≤ 1000 →
      let slots := 15 + pre.toNat
      go (backing s slots) bytes (initialFields slots) =
        some ⟨result,finalFields failed slots,[]⟩) :
    withMemory a pre s c go = some (expected a pre.toNat result failed) := by
  by_cases big : pre.toNat > 1000
  · rw [withMemory,too_large a pre big,expected,if_pos big]
    rfl
  have free (bytes : Nat) : destroy a c (.base bytes) = some [.release (.base bytes)] :=
    destroy_eq a c (some bytes)
  rw [withMemory,create_eq a fits pre (by omega),expected,if_neg big]
  dsimp only
  split
  · simp only [bind, Option.bind_some, resident_eq, run _ (by omega), status_eq, free]
    rfl
  · rfl

/-- When no secondary allocation can fail the finish reply is pure.
These clients can use the same reply even for a skipped finalizer. -/
def withResident {α : Type} (a : Allocator) (pre : UInt64) (s : Storage) (c : Cleanup)
    (go : DeclaredWorkspace.Workspace → Bool → Option α) : Option (Outcome α) :=
  withMemory a pre s c fun w bytes fields => do
    let reply ← finish a c bytes fields
    return ⟨← go w reply.value.truth,reply.fields,reply.trace⟩

theorem withResident_eq {α : Type} {a : Allocator} (fits : a.fits) (pre : UInt64)
    (s : Storage) (c : Cleanup) (go : DeclaredWorkspace.Workspace → Bool → Option α)
    (result : α) (run : ∀ slots, 15 ≤ slots → slots ≤ 1015 →
      go (backing s slots) true = some result) :
    withResident a pre s c go = some (expected a pre.toNat result false) := by
  unfold withResident
  apply withMemory_eq fits
  intro bytes ok
  simp only [bind,Option.bind_some,resident_finish,Value.truth,
    run _ (Nat.le_add_right 15 pre.toNat) (by omega)]
  rfl

end RegScript.CSource.Workspace
