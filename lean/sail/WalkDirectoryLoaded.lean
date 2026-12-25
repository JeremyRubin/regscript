import WalkDirectorySlices

/-! A single pre-scan memory image. The descriptor table and deque
  fields are at fixed offsets from the current stack pointer. Only
  the two summary words of each descriptor can change during scans. -/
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

def poolBase (v : Registers) := v 2+8184

def External (v : Registers) (size key : Nat) :=
  key+size ≤ v 2 ∨ v 2+10088 ≤ key

structure LayoutFields (domain : Nat → Prop) (v : Registers) (m : RAM)
    (program : List UInt8) (origin addr : Nat) (bytes : List Nat)
    (dir : ReleaseControl.Directory) : Prop where
  source : Source domain v origin addr bytes program m
  endPtr : origin+program.length < 2^64
  programAt : External v program.length origin
  constants : External v bytes.length addr
  machine : Cell domain v m 8 (v 10+352) (poolBase v)
  poolExternal : External v 8 (v 10+352)
  stack : Mapped domain 10088 (v 2)
  count : readLE m 4 (v 2+9728) = dir.routines.length
  cursors : readLE m 4 (v 2+9736) = dir.cursorBanks.length
  bank : ∀ i (inside : i < dir.cursorBanks.length),
    readLE m 1 (v 2+9776 + i) = dir.cursorBanks[i].toNat
  calls : readLE m 4 (v 2+10032) = 0
  masksClear : readLE m 4 (v 2+10056) = 0
  arity : ∀ (i : Nat) (b : UInt8), (ReleaseControl.arities dir)[i]? = some b →
    readLE m 1 (row v i+26) = b.toNat

structure Resolved (domain : Nat → Prop) (v : Registers) (m : RAM)
    (program : List UInt8) (origin addr : Nat) (bytes : List Nat)
    (dir : ReleaseControl.Directory) : Prop
    extends LayoutFields domain v m program origin addr bytes dir where
  span : ∀ (i : Nat) (b : Nat × List UInt8), (dir.starts.2.zip dir.routines)[i]? = some b →
    readLE m 8 (row v i) = origin+b.1 ∧ readLE m 8 (row v i+8) = b.2.length

structure Loaded (domain : Nat → Prop) (v : Registers) (m : RAM)
    (program : List UInt8) (origin addr : Nat) (bytes : List Nat)
    (dir : ReleaseControl.Directory) : Prop
    extends Resolved domain v m program origin addr bytes dir where
  pointer : readLE m 8 (v 2+8) = origin+dir.starts.1
  length : readLE m 8 (v 2+16) = dir.main.length

theorem Source.slice (src : Source domain v origin addr bytes program m)
    (fits : origin+program.length < 2^64) (cut : Slice program position wire) :
    Source domain v (origin+position) addr bytes wire m := by
  have := cut.inside
  have := src.wireAt.stack
  have := src.wireAt.state
  have := src.bound
  have := src.nonnull
  refine ⟨⟨by omega, fun k lo hi => src.wireAt.mapped k (by omega) (by omega),
    by omega, by omega⟩, ?_, by omega, by omega, src.rom, src.rodata, src.room, src.stack,
    src.state, src.apart, src.ordinals, src.ordinal⟩
  intro i b found
  rw [Nat.add_assoc]
  exact src.byte _ _ (cut.bytes _ _ found)

theorem RowChanges.external (same : RowChanges v 0 n a (installed v m))
    (small : n ≤ 255) (rgn : Region domain v size key) (away : External v size key) :
    ∀ k, key ≤ k → k < key+size → a k = m k := by
  have := rgn.state
  have := rgn.stack
  unfold External at away
  intro k lo hi
  rw [same k (by omega) (by omega) (by intro j _ h; unfold row; omega), installed,
    store_outside _ _ _ _ _ (by omega)]

theorem Loaded.sourceAt (data : Loaded domain v m program origin addr bytes dir)
    (same : RowChanges v 0 n a (installed v m)) (small : n ≤ 255) :
    Source domain v origin addr bytes program a := by
  let src := data.source
  refine ⟨src.wireAt, ?_, src.bound, src.nonnull, ?_, src.rodata,
    src.room, src.stack, src.state, src.apart, src.ordinals, src.ordinal⟩
  · intro i b found
    have bound : i < program.length := List.getElem?_eq_some_iff.mp found |>.choose
    exact (read_same _ _ fun k lo hi =>
      same.external small src.wireAt data.programAt k (by omega) (by omega)).trans (src.byte i b found)
  refine ⟨⟨src.rom.mapped, ?_⟩, src.rom.covers, src.rom.stack, src.rom.cursor⟩
  have := src.rom.stack
  have := src.rodata
  have away := data.constants
  unfold External at away
  intro i inside
  rw [same (addr + i) (by omega) (by omega) (by intro j _ h; unfold row; omega),
    installed, store_outside _ _ _ _ _ (by omega)]
  exact src.rom.bytes i inside

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
