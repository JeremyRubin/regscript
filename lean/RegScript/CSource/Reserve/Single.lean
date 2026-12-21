import RegScript.CSource.Reserve.Entry
import RegScript.CSourceReleasePublic

namespace RegScript.CSource.Reserve

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- One compute input on the stack of verify_input. Only the tick
store escapes into the verifier machine. -/
def single (block : UInt32) (physical : Nat) (code : List UInt8) : Option (Option UInt32) := do
  let result ← run source ⟨some block,true,true,1⟩ [⟨physical,some ⟨code,true⟩⟩]
  return result.map fun pair => pair.2.toUInt32

theorem single_eq (e : PooledEntry.Input)
    (physical : e.physical ≤ 4000000) (size : e.decoded.length ≤ 4000000)
    (expanded : e.decoded.length ≤ 16 * e.physical) :
    single Compute.blockLimit.toUInt32 e.physical e.decoded = some (ReleasePublic.rawBudget e) := by
  let record : Record := ⟨e.physical,some ⟨e.decoded,true⟩⟩
  have resolve_one : resolve record =
      (Compute.readHeader (e.decoded.map UInt8.toFin)).map
        fun (h,_) => Compute.Input.register e.physical h.declared := by
    simp [resolve, record, Nat.not_lt_of_ge physical, Nat.not_lt_of_ge size, Nat.not_lt_of_ge expanded]
  have one := run_eq Compute.blockLimit.toUInt32 [record] true (by simp)
  change run source ⟨some Compute.blockLimit.toUInt32,true,true,1⟩ [record] = _ at one
  rw [single, one, ReleasePublic.rawBudget, Header.read_header_eq]
  simp only [List.mapM_cons, resolve_one, List.mapM_nil,
    show Compute.blockLimit.toUInt32.toNat = Compute.blockLimit from rfl]
  cases Compute.readHeader (e.decoded.map UInt8.toFin) with
  | none => rfl
  | some pair =>
    obtain ⟨h,t⟩ := pair
    simp only [bind, pure, Option.map_some, Option.bind_some]
    cases Admission.reserve Compute.blockLimit [.register e.physical h.declared] <;> rfl

end RegScript.CSource.Reserve
