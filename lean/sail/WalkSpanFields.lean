import WalkSpanTake

/-! Writing a body or main span and advancing the reader cannot change
  a signature, the bank table or the bytes used as scan input. -/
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
variable {program : List UInt8} {cost size key value : Nat}
variable {take pos len dest back : Nat}

def SpanDest (v : Registers) (dest : Nat) : Prop :=
  dest = v 2+8 ∨ ∃ i, i < 255 ∧ dest = row v i

theorem SpanDest.bounds (h : SpanDest v dest) : v 2+8 ≤ dest ∧ dest+16 ≤ v 2+8184 := by
  rcases h with rfl | ⟨j, small, rfl⟩
  · omega
  unfold row
  omega

theorem SpanDest.arity (h : SpanDest v dest) (j : Nat) :
    row v j+26 < dest ∨ dest+16 ≤ row v j+26 := by
  rcases h with rfl | ⟨k, _, rfl⟩ <;> unfold row <;> omega

theorem SpanChanges.external (change : SpanChanges v dest a m) (place : SpanDest v dest)
    (safe : External v size key) : ∀ k, key ≤ k → k < key+size → a k = m k := by
  have := place.bounds
  unfold External at safe
  exact fun k lo hi => change k (by omega) (by omega)

theorem LayoutFields.keep (fields : LayoutFields domain v m program origin addr bytes dir)
    (change : SpanChanges v dest a m) (place : SpanDest v dest)
    (facts : NanoBase.DirectorySpans.Facts dir program.length) : LayoutFields domain v a program origin addr bytes dir := by
  have := place.bounds
  let src := fields.source
  have labels : ∀ (i : Nat) (b : UInt8), program[i]? = some b → readLE a 1 (origin + i) = b.toNat := by
    intro i b found
    have inside : i < program.length := List.getElem?_eq_some_iff.mp found |>.choose
    exact (read_same _ _ (fun k lo hi => change.external place fields.programAt k
      (by omega) (by omega))).trans (src.byte i b found)
  have rom : Constants domain v addr bytes a := by
    refine ⟨⟨src.rom.mapped, ?_⟩, src.rom.covers, src.rom.stack, src.rom.cursor⟩
    intro i inside
    exact (change.external place fields.constants _ (by omega) (by omega)).trans (src.rom.bytes i inside)
  have fixed := facts.cursors
  refine ⟨⟨src.wireAt, labels, src.bound, src.nonnull, rom, src.rodata, src.room, src.stack,
      src.state, src.apart, src.ordinals, src.ordinal⟩, fields.endPtr, fields.programAt,
    fields.constants, ⟨fields.machine.toRegion, (read_same _ _
      (change.external place fields.poolExternal)).trans fields.machine.read⟩, fields.poolExternal,
    fields.stack, (read_same _ _ ?_).trans fields.count, (read_same _ _ ?_).trans fields.cursors,
    fun i h => (read_same _ _ ?_).trans (fields.bank i h),
    (read_same _ _ ?_).trans fields.calls,
    (read_same _ _ ?_).trans fields.masksClear, fun i b h => (read_same _ _ ?_).trans (fields.arity i b h)⟩
  iterate 5 exact fun _ _ _ => change _ (by omega) (by omega)
  intro k lo hi
  have start := place.arity i
  have small := List.getElem?_eq_some_iff.mp h |>.choose
  rw [ReleaseControl.arities, List.length_map, facts.arities] at small
  have := facts.routines
  unfold row at start lo hi
  exact change _ (by omega) (by omega)

theorem Resolved.load (fields : Resolved domain v m program origin addr bytes dir)
    (span : Taken v m a origin dir.starts.1 program.length (v 2+8) dir.main.length)
    (facts : NanoBase.DirectorySpans.Facts dir program.length) : Loaded domain v a program origin addr bytes dir := by
  refine ⟨⟨fields.keep span.outside (.inl rfl) facts, ?_⟩, span.pointer, span.size⟩
  intro i b found
  obtain ⟨ptr, len⟩ := fields.span i b found
  have small : i < (dir.starts.2.zip dir.routines).length := List.getElem?_eq_some_iff.mp found |>.choose
  rw [List.length_zip] at small
  have := facts.routines
  refine ⟨(read_same _ _ ?_).trans ptr, (read_same _ _ ?_).trans len⟩
  all_goals
    intro k lo hi
    unfold row at lo hi
    exact span.outside k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
