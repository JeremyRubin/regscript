import WalkRoutineRun

/-! The routine setup zeroes both descriptor words with a single store.
  An empty byte range goes directly to the next directory entry. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.DepthWalk

variable {domain : Nat → Prop} {v w t : Registers} {pc p start d addr : Nat}
  {m a z : RAM} {wire : List UInt8} {st : State} {s : Cpu}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
variable {site fuel : Nat} {u r : Registers} {result : Wire.PreflightResult}
variable {slot offset here value previous : Nat} {peak : RoutineDepth.Frames}
  {position : Nat}

def initializedRoutine (v : Registers) (m : RAM) (slot p len : Nat) :=
  storeLE (initReader v m p len 1) 8 (slot+16) 0

private theorem cleared {base : Nat} (zero : readLE a 8 base = 0) :
    readLE a 4 base = 0 ∧ readLE a 4 (base+4) = 0 := by
  change readLE a 4 base = 0 ∧ readLE a 4 (base+1+1+1+1) = 0
  simp only [readLE] at zero ⊢
  constructor <;> omega

theorem RoutineArgs.initialState (args : RoutineArgs domain v r slot)
    (input : RoutineInput domain v m slot p addr bytes wire d dir position) (ptr : r 10 = p) :
    RoutineState v slot p wire (initial wire) ⟨0,0⟩
      (initializedRoutine v m slot p wire.length) m := by
  let a := initReader v m p wire.length 1
  let z := initializedRoutine v m slot p wire.length
  obtain ⟨src, _⟩ := input m (fun _ _ => rfl)
  have before : RoutineChanges v slot a m := fun i sp rd _ => initReader.scratch i sp rd
  have writes : PeakWrites slot z a := fun i h => store_outside _ _ _ _ _ h
  have keep := writes.reader args.fields
  have valid := valid_initial wire
  have state : ScanState v z (initial wire) :=
    writes.state args.fields (initReader.state src.bound) valid
  have fit : p < 2^64 := ptr ▸ args.fits 10
  have mem : Memory domain v p addr bytes wire a := initReader.input src fit
  have flag : readLE a 1 (v 12+468) = 1 := by
    unfold a initReader
    iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  have zero : readLE z 8 (slot+16) = 0 := read_store _ _ _ _ (by decide)
  obtain ⟨left, right⟩ := cleared zero
  refine ⟨before.store writes, (read_same _ _ ?_).trans mem.data,
    (read_same _ _ ?_).trans flag, ⟨left, right, by decide, by decide⟩, state, valid⟩
  all_goals exact fun i lo hi => keep i (by omega) (by omega)

theorem RoutineCode.enter (code : RoutineCode (loadLinked text 0) site start)
    (image : Link.Image text) (args : RoutineArgs domain v r slot)
    (hit : Link.AtPC text domain s fuel (site-8) r m) (pointer : r 10 = p)
    (len : r 11 = wire.length) :
    Link.AtPC text domain s (fuel+8) (if active (initial wire) then site else site-21)
      r (initializedRoutine v m slot p wire.length) := by
  apply hit.then_segment image (by decide)
  rw [code.init, pointer, len, args.one, (args.toMeasureArgs.dest 16 (by decide) (by decide)).1]
  refine initTrace.stores args.stack args.base (by decide) (Link.Reaches.store rfl ?_)
  by_cases empty : wire.length = 0
  · rw [if_pos empty, if_neg (show ¬active (initial wire) by simp [active, initial, empty])]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg empty, if_pos (show active (initial wire) from .inr (Nat.pos_of_ne_zero empty))]
  exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
