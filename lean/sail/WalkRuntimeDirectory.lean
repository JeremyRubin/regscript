import WalkRuntimeDefault

/-! On a complete scan the summary stores are the only changes in
  the routine records. Keep the original wire, pointers, lengths,
  arities, return masks, cursor bindings and bank allocation fields. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {base layout raw cap cursors count : Nat}
variable {p k size : Nat} {dir : ReleaseControl.Directory}
open ReleaseDirectory (Bank)

def ReturnMasks (v : Registers) (m : RAM) (dir : ReleaseControl.Directory) :=
  ∀ i value, dir.returns[i]? = some value → readLE m 2 (row v i+24) = value

structure RuntimeDirectory (domain : Nat → Prop) (v : Registers) (m : RAM)
    (program : List UInt8) (origin addr : Nat) (bytes : List Nat) (dir : ReleaseControl.Directory)
    : Prop extends Loaded domain v m program origin addr bytes dir where
  table : readLE m 8 (v 2+9760) = v 2+24
  masks : ReturnMasks v m dir
  storage : BankStorage v m dir.banks dir.bankBytes

theorem Loaded.afterScan (data : Loaded domain v m program origin addr bytes dir)
    (args : TableArgs domain v w)
    (same : RowChanges v 0 dir.routines.length a (installed v m))
    (facts : NanoBase.DirectorySpans.Facts dir program.length) :
    Loaded domain v a program origin addr bytes dir := by
  have := facts.cursors
  have := facts.routines
  have ptr : Cell domain v a 8 (v 10+344) (poolBase v) :=
    ⟨data.machine.toRegion, (read_same _ _
      (same.external facts.routines data.machine.toRegion data.poolExternal)).trans data.machine.read⟩
  refine ⟨⟨⟨data.sourceAt same facts.routines, data.endPtr, data.programAt, data.constants, ptr,
    data.poolExternal, data.stack, (data.countAt args same).read, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · refine (data.localCell args same (by omega) (by omega) (by omega) ?_ data.cursors).read
    intro j bound; unfold row; omega
  · intro i inside
    refine (data.localCell args same (by omega) (by omega) (by omega) ?_ (data.bank i inside)).read
    intro j bound; unfold row; omega
  · refine (data.localCell args same (by omega) (by omega) (by omega) ?_ data.calls).read
    intro j bound; unfold row; omega
  · refine (data.localCell args same (by omega) (by omega) (by omega) ?_ data.masksClear).read
    intro j bound; unfold row; omega
  · intro i b found
    have bound := (List.getElem?_eq_some_iff.mp found).choose
    rw [ReleaseControl.arities, List.length_map, facts.arities] at bound
    refine (data.localCell args same ?_ ?_ ?_ ?_ (data.arity i b found)).read
    all_goals unfold row; intros; omega
  · intro i b found
    have item := data.rowAt args same facts.routines found
    exact ⟨item.pointer.read, item.length.read⟩
  · refine (data.localCell args same (by omega) (by omega) (by omega) ?_ data.pointer).read
    intro j bound; unfold row; omega
  refine (data.localCell args same (by omega) (by omega) (by omega) ?_ data.length).read
  intro j bound; unfold row; omega

theorem ReturnMasks.afterScan (masks : ReturnMasks v m dir)
    (data : Loaded domain v m program origin addr bytes dir) (args : TableArgs domain v w)
    (same : RowChanges v 0 dir.routines.length a (installed v m))
    (facts : NanoBase.DirectorySpans.Facts dir program.length) :
    ReturnMasks v a dir := by
  intro i value found
  have := facts.routines
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [facts.returns] at bound
  refine (data.localCell args same ?_ ?_ ?_ ?_ (masks i value found)).read
  all_goals unfold row; intros; omega

theorem Loaded.runtime (data : Loaded domain v m program origin addr bytes dir)
    (args : TableArgs domain v w) (same : RowChanges v 0 dir.routines.length a (installed v m))
    (facts : NanoBase.DirectorySpans.Facts dir program.length)
    (masks : ReturnMasks v m dir) (storage : BankStorage v m dir.banks dir.bankBytes) :
    RuntimeDirectory domain v a program origin addr bytes dir := by
  have := args.state
  have := facts.routines
  refine ⟨data.afterScan args same facts, (data.tablePointer args same facts.routines).read,
    masks.afterScan data args same facts, storage.keep ?_ (same.localOnly args.state facts.routines)⟩
  intro k lo hi
  rw [same k (by omega) (by omega) (by intro j _ h; unfold row; omega),
    installed, store_outside _ _ _ _ _ (by omega)]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
