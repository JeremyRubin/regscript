import WalkSpanStep

/-! The start of the concatenated routine bodies is determined by the
  main offset and the stored lengths. An alias has stored length zero. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open NanoBase.DirectorySpans

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}
variable {program : List UInt8} {cost size key value : Nat}
variable {take pos len dest back : Nat}
variable {sizes : List Nat} {spans : List Span} {span last : Span} {prior : Option Span}
variable {plan : Plan}

def widthsOf (plan : Plan) := plan.descriptors.map ReleaseDirectory.Descriptor.size

def bodyStart (plan : Plan) := plan.main.start - (widthsOf plan).sum

private theorem splitCount (ok : split len pos sizes prior = some (spans,last)) :
    spans.length = sizes.length ∧ pos+sizes.sum = last.start := by
  induction sizes generalizing pos prior spans with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons n sizes ih =>
    simp only [split, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, _, _, ⟨rest, main⟩, tail, done⟩ := ok
    cases done
    obtain ⟨length, end_⟩ := ih tail
    exact ⟨congrArg Nat.succ length, (Nat.add_assoc pos n sizes.sum).symm.trans end_⟩

theorem planSplit (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    split program.length (bodyStart plan) (widthsOf plan) = some (plan.routines, plan.main) ∧
    plan.routines.length = (widthsOf plan).length := by
  simp only [ReleaseLocations.parse, NanoBase.DirectorySpans.parse,
    bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨_, _, _, _, _, _, _, _, ⟨rs, main⟩, parts, done⟩ := parsed
  cases done
  obtain ⟨length, offset⟩ := splitCount parts
  refine ⟨?_, length⟩
  dsimp only [bodyStart, widthsOf]
  rw [← offset, Nat.add_sub_cancel]
  simp only [List.length_map] at parts ⊢
  exact parts

theorem planParse (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    ReleaseDirectory.parse program = some ((ReleaseLocations.directory program plan),cost) := by
  rw [← ReleaseLocations.parse_eq, parsed]
  rfl

theorem planCount (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    (widthsOf plan).length ≤ 255 := by
  have count := (NanoBase.DirectorySpans.facts (planParse parsed)).routines
  rw [ReleaseLocations.routine_count, (planSplit parsed).2] at count
  exact count

theorem HasSpans.resolve (parsed : ReleaseLocations.parse program = some (plan,cost))
    (fields : LayoutFields domain v m program origin addr bytes (ReleaseLocations.directory program plan))
    (all : HasSpans v m origin 0 plan.routines) :
    Resolved domain v m program origin addr bytes (ReleaseLocations.directory program plan) := by
  refine ⟨fields, ?_⟩
  intro j body found
  obtain ⟨offset, wire⟩ := body
  obtain ⟨pos, range⟩ := List.getElem?_zip_eq_some.mp found
  change (plan.routines.map (·.start))[j]? = some offset at pos
  rw [List.getElem?_map] at pos
  obtain ⟨span, inside, start⟩ := Option.map_eq_some_iff.mp pos
  have entry := all j span inside
  rw [Nat.zero_add] at entry
  rw [ReleaseLocations.routine_lookup, inside] at range
  cases start
  cases range
  have size := (ReleaseLocations.parse_valid parsed).routine_length (List.mem_of_getElem? inside)
  exact ⟨entry.pointer, entry.size.trans size.symm⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
