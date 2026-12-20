import RegScript.CSource.Directory.Plan

namespace RegScript.CSource.DequeControl
open Driver (Status)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Decision where
  | reject | succeed | execute

def decideScan (p : Plan) (s : Status) : Decision :=
  if p.stop s then (if p.early s then .succeed else .reject) else .execute

theorem scan_eq (s : Status) :
    decideScan plan s = match s with
      | .complete => .execute
      | .marker => .succeed
      | _ => .reject := by cases s <;> rfl

theorem complete_eq (s : Status) : plan.complete s = true ↔ s = .complete := by
  cases s <;> decide

theorem drained_eq (empty : Bool) : plan.drained empty = empty := by rfl

def FreeSource.argument {α : Type} (owned : Option α) (storage : α) : FreeSource → Option α
  | .owned => owned
  | .storage => some storage

theorem release_eq {α : Type} (owned : Option α) (storage : α) :
    plan.release.argument owned storage = owned := by rfl

theorem start_eq : plan.start = 0 := by rfl

theorem dimensions : plan.storage.registers = 15 ∧ plan.storage.cursorWidth = 4 :=
  ⟨rfl, rfl⟩

theorem owns_eq : plan.storage.owns = fun arrays overflow => arrays || overflow := by rfl

theorem allocate_eq : plan.storage.allocate = fun arrays =>
    if arrays then Allocation.zero else Allocation.fresh := by rfl

theorem round_trip :
    decode (RestrictedC.Verifier.Batch.runDequeProgram.tree false) = some plan := by
  rw [← source_eq]
  exact (Option.some_get decoded).symm

end RegScript.CSource.DequeControl
