import WalkDirectoryLoaded

/-! Discharge the per-row separation conditions from the fixed table
  stride. An arity byte follows the two writable summary fields. -/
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

theorem Loaded.localRegion (data : Loaded domain v m program origin addr bytes dir) (args : TableArgs domain v r)
    (lo : v 2 ≤ key) (hi : key+size ≤ v 2+10088) : Region domain v size key := by
  have := args.stack.room
  have := args.state
  exact ⟨by omega, fun k l h => data.stack k (by omega) (by omega), .inr lo, .inl (by omega)⟩

theorem Loaded.localCell (data : Loaded domain v m program origin addr bytes dir)
    (args : TableArgs domain v r) (same : RowChanges v 0 dir.routines.length a (installed v m))
    (lo : v 2 ≤ key) (hi : key+size ≤ v 2+10088)
    (outside : key+size ≤ v 2+9760 ∨ v 2+9768 ≤ key)
    (separate : ∀ j, j < dir.routines.length → key+size ≤ row v j+16 ∨ row v j+24 ≤ key)
    (read : readLE m size key = value) : Cell domain v a size key value := by
  have := args.state
  refine ⟨data.localRegion args lo hi, (read_same _ _ ?_).trans read⟩
  intro k left right
  rw [same k (by omega) (by omega) (by intro j _ h; have := separate j h; omega),
    installed, store_outside _ _ _ _ _ (by omega)]

theorem Loaded.tablePointer (data : Loaded domain v m program origin addr bytes dir)
    (args : TableArgs domain v r) (same : RowChanges v 0 dir.routines.length a (installed v m))
    (small : dir.routines.length ≤ 255) : Cell domain v a 8 (poolBase v+1576) (v 2+24) := by
  have := args.state
  have := args.stack.room
  change Cell domain v a 8 (v 2+9760) (v 2+24)
  refine ⟨data.localRegion args (by omega) (by omega), ?_⟩
  have read : readLE (installed v m) 8 (v 2+9760) = v 2+24 :=
    read_store _ _ _ _ (show v 2+24 < 2^64 by omega)
  refine (read_same _ _ ?_).trans read
  intro k lo hi
  exact same k (by omega) (by omega) (fun j _ h => .inr (by unfold row; omega))

theorem Loaded.rowAt (data : Loaded domain v m program origin addr bytes dir)
    (args : TableArgs domain v r) (same : RowChanges v 0 dir.routines.length a (installed v m))
    (small : dir.routines.length ≤ 255) (found : (dir.starts.2.zip dir.routines)[i]? = some body) :
    Row domain v a i origin body := by
  have b := List.getElem?_eq_some_iff.mp found |>.choose
  rw [List.length_zip] at b
  obtain ⟨ptr, len⟩ := data.span i body found
  refine ⟨data.localCell args same ?_ ?_ ?_ ?_ ptr, data.localCell args same ?_ ?_ ?_ ?_ len,
    data.localRegion args ?_ ?_⟩
  all_goals unfold row; intros; omega

theorem Loaded.mainSpan (data : Loaded domain v m program origin addr bytes dir) (args : TableArgs domain v r) :
    Cell domain v (installed v m) 8 (v 2+8) (origin+dir.starts.1) ∧
    Cell domain v (installed v m) 8 (v 2+16) dir.main.length := by
  refine ⟨data.localCell args RowChanges.refl ?_ ?_ ?_ ?_ data.pointer,
    data.localCell args RowChanges.refl ?_ ?_ ?_ ?_ data.length⟩
  all_goals first | omega | intro j _; unfold row; omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
