import RegScript.CSource.Workspace.Finish
import RegScript.CSource.Workspace.Resident

namespace RegScript.CSource.Workspace

/-- A null constructor prevents the host from calling the verifier.
A verifier rejection is a completed call. Unsupported evaluations
remain none. -/
inductive Outcome (α : Type) where
  | unavailable
  | completed (result : α) (error : Value) (events : List Event)

/-- Host protocol for one declared call. The body sees the payload
and any separate bank allocation. The reply to a conditional finish
call is pure on the resident fields, even on paths that skip it. -/
def withResident {α : Type} (a : Allocator) (pre : UInt64) (s : Storage) (c : Cleanup)
    (go : DeclaredWorkspace.Workspace → Bool → Option α) : Option (Outcome α) := do
  let .returned ptr st ← create a pre | none
  match ptr with
  | .null => return .unavailable
  | .base bytes =>
    let w ← resident s st.fields
    let reply ← finish a c bytes st.fields
    let result ← go w reply.value.truth
    let status ← query a c bytes reply.fields
    let freed ← destroy a c ptr
    return .completed result status.value (reply.trace ++ status.trace ++ freed)
  | _ => none

def expected {α : Type} (a : Allocator) (n : Nat) (result : α) : Outcome α :=
  if n > 1000 then .unavailable
  else
    let bytes := a.header + (15 + n) * 520
    if a.malloc bytes then .completed result (.num 0) [.release (.base bytes)]
    else .unavailable

theorem withResident_eq {α : Type} {a : Allocator} (fits : a.fits) (pre : UInt64)
    (s : Storage) (c : Cleanup) (go : DeclaredWorkspace.Workspace → Bool → Option α)
    (result : α) (run : ∀ slots, 15 ≤ slots → slots ≤ 1015 →
      go (backing s slots) true = some result) :
    withResident a pre s c go = some (expected a pre.toNat result) := by
  by_cases big : pre.toNat > 1000
  · rw [withResident,too_large a pre big,expected,if_pos big]
    rfl
  have free (bytes : Nat) : destroy a c (.base bytes) = some [.release (.base bytes)] :=
    destroy_eq a c (some bytes)
  rw [withResident,create_eq a fits pre (by omega),expected,if_neg big]
  dsimp only
  split
  · simp only [bind, Option.bind_some, resident_eq, resident_finish, Value.truth,
      run _ (Nat.le_add_right 15 pre.toNat) (by omega), resident_error, free]
    rfl
  · rfl

end RegScript.CSource.Workspace
