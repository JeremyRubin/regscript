import WalkDirectoryCells

/-! Read directory counts, cursor banks, signatures and body pointers
  from their concrete stack locations. Parsing bounds all array indices. -/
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

theorem Loaded.countAt (data : Loaded domain v m program origin addr bytes dir)
    (args : TableArgs domain v r) (same : RowChanges v 0 dir.routines.length a (installed v m)) :
    Cell domain v a 4 (v 2+9728) dir.routines.length := by
  refine data.localCell args same (by omega) (by omega) (by omega) ?_ data.count
  intro j bound
  unfold row
  omega

private theorem Loaded.lookup (data : Loaded domain v m program origin addr bytes dir)
    (args : TableArgs domain v r) (same : RowChanges v 0 dir.routines.length a (installed v m))
    (facts : NanoBase.DirectorySpans.Facts dir program.length)
    (id arity : UInt8) (found : (ReleaseControl.arities dir)[id.toNat]? = some arity) :
    Cell domain v a 1 (row v id.toNat+26) arity.toNat ∧
    ∃ offset, dir.starts.2[id.toNat]? = some offset ∧
      Cell domain v a 8 (row v id.toNat) (origin+offset) := by
  have bound := List.getElem?_eq_some_iff.mp found |>.choose
  rw [ReleaseControl.arities, List.length_map, facts.arities] at bound
  have := facts.routines
  constructor
  · refine data.localCell args same ?_ ?_ ?_ ?_ (data.arity id.toNat arity found)
    all_goals unfold row; intros; omega
  have here : id.toNat < dir.starts.2.length := by rw [facts.starts]; exact bound
  have start := List.getElem?_eq_getElem here
  have pair : (dir.starts.2.zip dir.routines)[id.toNat]? = some (dir.starts.2[id.toNat], dir.routines[id.toNat]) :=
    List.getElem?_zip_eq_some.mpr ⟨start, List.getElem?_eq_getElem bound⟩
  exact ⟨_, start, (data.rowAt args same facts.routines pair).pointer⟩

theorem Loaded.contents (data : Loaded domain v m program origin addr bytes dir)
    (args : TableArgs domain v r) (same : RowChanges v 0 dir.routines.length a (installed v m))
    (facts : NanoBase.DirectorySpans.Facts dir program.length) {current : Option Nat}
    (location : ∀ pos, current = some pos → p = origin + pos) :
    Contents domain v a (poolBase v) p dir current := by
  have nr : (ReleaseControl.arities dir).length = dir.routines.length := by
    rw [ReleaseControl.arities, List.length_map, facts.arities]
  have := facts.cursors
  have := facts.routines
  have total := data.countAt args same
  have machine : Cell domain v a 8 (v 10+352) (poolBase v) :=
    ⟨data.machine.toRegion, (read_same _ _
      (same.external facts.routines data.machine.toRegion data.poolExternal)).trans data.machine.read⟩
  refine ⟨by unfold poolBase; omega, machine, ?_, facts.cursors, ?_,
    by omega, by rw [facts.returns]; omega, by rw [nr]; exact total,
    by omega, ?_, v 2+24, origin, location, ?_⟩
  · refine data.localCell args same ?_ ?_ ?_ ?_ data.cursors
    all_goals unfold poolBase; try unfold row
    all_goals intros; omega
  · intro i h
    have ptr : poolBase v + i + 1592 = v 2+9776 + i := by unfold poolBase; omega
    rw [ptr]
    refine data.localCell args same (by omega) (by omega) (by omega) ?_ (data.bank i h)
    intro j bound; unfold row; omega
  · intro _
    refine data.localCell args same ?_ ?_ ?_ ?_ data.calls
    all_goals unfold poolBase; try unfold row
    all_goals intros; omega
  intro id arity found
  obtain ⟨signature, body⟩ := data.lookup args same facts id arity found
  exact ⟨data.tablePointer args same facts.routines, signature, fun _ => body⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
