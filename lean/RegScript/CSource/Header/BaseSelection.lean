import RegScript.CSource.Walk.Code
import RegScript.CSourceScanBase

namespace RegScript.CSource.BaseScan
open RestrictedC.Verifier.Walk (skipVector)
open Clang

set_option maxRecDepth 8192

theorem vector_iff (t : Tree) : Clang.read t = Dispatch.lookup "skip_vector" ↔
    t = skipVector.tree false :=
  Dispatch.generator_iff (Walk.generated skipVector ⟨0,by decide⟩ rfl) t

theorem base_iff (t : Tree) : Clang.read t = Dispatch.lookup "scan_base" ↔
    t = RestrictedC.Verifier.Walk.scanBase.tree false :=
  Dispatch.generator_iff (Walk.generated RestrictedC.Verifier.Walk.scanBase ⟨1,by decide⟩ rfl) t

/-- Lookup and decoding failures are distinct from an INVALID result. -/
def execute (h : UInt8) (mem : Bytes) (r : Reader) : Option (Driver.Status × Option Wire.Frame) := do
  let steps ← (Dispatch.lookup "skip_vector").bind decodeVector
  let sw ← (Dispatch.lookup "scan_base").bind (decode code)
  return run steps sw h mem r

theorem execute_eq (h : UInt8) (mem : Bytes) (r : Reader) :
    execute h mem r = some (if (scanBaseFrame h mem r).isSome then .complete else .invalid,
      scanBaseFrame h mem r) := by
  unfold execute
  rw [← (vector_iff _).mpr rfl,← (base_iff _).mpr rfl,vector_round_trip,round_trip]
  simp only [Option.bind_eq_bind,Option.bind_some,run_eq,pure]

end RegScript.CSource.BaseScan
