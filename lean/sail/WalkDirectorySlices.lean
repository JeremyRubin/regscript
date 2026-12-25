import WalkDirectoryScan
import RegScript.ReleaseLocations

/-! Recover the byte ranges used by preflight from the parsed program.
  A physical caller supplies one program image, including aliases. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}

variable {program : List UInt8} {cost : Nat}

structure Slice (program : List UInt8) (position : Nat) (wire : List UInt8) : Prop where
  inside : position+wire.length ≤ program.length
  bytes : ∀ i b, wire[i]? = some b → program[position + i]? = some b

theorem Slice.take (program : List UInt8) (pos size : Nat) (fits : pos ≤ program.length) :
    Slice program pos ((program.drop pos).take size) := by
  constructor
  · rw [List.length_take, List.length_drop]
    omega
  intro i b found
  rw [List.getElem?_take] at found
  split at found
  · exact List.getElem?_drop.symm.trans found
  contradiction

structure Slices (program : List UInt8) (dir : ReleaseControl.Directory) : Prop where
  main : Slice program dir.starts.1 dir.main
  last : dir.starts.1+dir.main.length = program.length
  routine : ∀ (i : Nat) (b : Nat × List UInt8), (dir.starts.2.zip dir.routines)[i]? = some b → Slice program b.1 b.2

theorem slices (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    Slices program dir := by
  rw [← ReleaseLocations.parse_eq] at parsed
  obtain ⟨⟨plan, charge⟩, ok, eq⟩ := Option.map_eq_some_iff.mp parsed
  cases eq
  have valid := ReleaseLocations.parse_valid ok
  have := valid.main
  have start : (ReleaseLocations.directory program plan).starts.1 = plan.main.start := rfl
  constructor
  · rw [start, valid.main_eq.1]
    simpa only [List.take_length] using
      Slice.take program plan.main.start (program.drop plan.main.start).length (by omega)
  · rw [start, valid.main_eq.1, List.length_drop]
    omega
  intro j b found
  obtain ⟨pos, wire⟩ := b
  obtain ⟨offset, span⟩ := List.getElem?_zip_eq_some.mp found
  change (plan.routines.map (·.start))[j]? = some pos at offset
  rw [List.getElem?_map] at offset
  obtain ⟨range, inside, base⟩ := Option.map_eq_some_iff.mp offset
  rw [ReleaseLocations.routine_lookup, inside] at span
  cases base
  cases span
  have limit := (valid.routine range (List.mem_of_getElem? inside)).2
  exact Slice.take _ _ _ (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
