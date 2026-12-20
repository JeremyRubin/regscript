import RegScript.CSource.Directory.Control
import RegScript.CSource.Workspace.Finish
import RegScript.CSource.Clang.Verifier

namespace RegScript.CSource.Workspace
open RestrictedC.Verifier

/-- The declaration reader supplies the enum values. Check the entire
assignment before letting it update the live workspace. -/
def bankError (a : Allocator) (bytes : Nat) (fields : Store) : Option Store := do
  let source := DequeControl.plan.storage.onFailure
  let store ← Clang.expression source
  guard (source.same (store.tree .ullong))
  let start : State := {params := [],locals := [("w",.base bytes)],fields}
  let .next after ← execute a start (.eval store) | none
  return after.fields

def allocationError (fields : Store) : Store := ("error",.num 1) :: fields

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem bankError_eq (a : Allocator) (bytes : Nat) (fields : Store) :
    bankError a bytes fields = some (allocationError fields) := by rfl

theorem bankError_finish (a : Allocator) (c : Cleanup) (bytes slots : Nat) :
    let fields := allocationError (initialFields slots)
    finish a c bytes fields = some ⟨.num 0,fields,[]⟩ := by
  intro fields
  rw [finish,finish_recovered]
  rfl

end RegScript.CSource.Workspace
