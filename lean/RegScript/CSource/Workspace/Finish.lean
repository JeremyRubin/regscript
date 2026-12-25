import RegScript.CSource.Workspace.Cleanup

namespace RegScript.CSource.Workspace
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

set_option maxRecDepth 8192

private def checked (error : Nat) : Value :=
  .num ((Value.num ((error % 2^32 == 0).toNat)).truth.toNat)

private theorem checked_eq (e : UInt32) : checked e.toNat = .num ((e.toNat == 0).toNat) := by
  rw [checked,Nat.mod_eq_of_lt e.toNat_lt]
  cases e.toNat == 0 <;> rfl

theorem resident_finish (a : Allocator) (c : Cleanup) (bytes slots : Nat) :
    finish a c bytes (initialFields slots) = some ⟨.num 1,initialFields slots,[]⟩ := by
  rw [finish,finish_recovered]
  rfl

theorem resident_error (a : Allocator) (c : Cleanup) (bytes slots : Nat) :
    query a c bytes (initialFields slots) = some ⟨.num 0,initialFields slots,[]⟩ := by
  rw [query,error_recovered]
  rfl

def afterCallback (c : Cleanup) (fields : Store) : Store :=
  writeField "error" (.num (c.callback fields).toNat) fields

/-- Call the optional backend exactly once and read the resulting
error code before returning, including when the backend reports a failure. -/
theorem finish_eq (a : Allocator) (c : Cleanup) (bytes : Nat)
    (external : Bool) (e : UInt32) (rest : Store) :
    let fields : Store := ("external",if external then .external else .null) ::
      ("error",.num e.toNat) :: rest
    let status := if external then c.callback fields else e
    finish a c bytes fields = some ⟨.num (status.toNat == 0).toNat,
      if external then afterCallback c fields else fields,
      if external then [.callback fields] else []⟩ := by
  intro fields status
  rw [finish,finish_recovered,← checked_eq status]
  cases external <;> rfl

end RegScript.CSource.Workspace
