import WalkRoutineFields

/-! Separate the descriptor's writable eight bytes from the routine's
  input and its signature fields. The entire reader can be scratch
  on entry. After setup its pointer and definition flag must survive. -/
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

def RoutineChanges (v : Registers) (slot : Nat) (a m : RAM) : Prop :=
  ∀ i, (i < v 2-4016 ∨ v 2 ≤ i) → (i < v 12 ∨ v 12+472 ≤ i) →
    (i < slot+16 ∨ slot+24 ≤ i) → a i = m i

theorem RoutineChanges.step (before : RoutineChanges v slot a m) (scan : ScanChanges v z a) :
    RoutineChanges v slot z m :=
  fun i sp rd outside => (scan i sp (by omega) (by omega)).trans (before i sp rd outside)

theorem RoutineChanges.store (before : RoutineChanges v slot a m) (write : PeakWrites slot z a) :
    RoutineChanges v slot z m :=
  fun i sp rd outside => (write i outside).trans (before i sp rd outside)

/-- The program and directory fields used for scanning must be readable
independently of the contents of the two output words. -/
def RoutineInput (domain : Nat → Prop) (v : Registers) (m : RAM) (slot p addr : Nat)
    (bytes : List Nat) (wire : List UInt8) (d : Nat) (dir : ReleaseControl.Directory)
    (position : Nat) :=
  ∀ a, PeakWrites slot a m → Source domain v p addr bytes wire a ∧
    Contents domain v a d p dir (some position)

theorem RoutineInput.read (input : RoutineInput domain v m slot p addr bytes wire d dir position) (change : RoutineChanges v slot a m) :
    Source domain v p addr bytes wire a ∧ Contents domain v a d p dir (some position) := by
  let updated : RAM := fun i => if i < slot+16 ∨ slot+24 ≤ i then m i else a i
  have write : PeakWrites slot updated m := fun i h => if_pos h
  have scratch : Scratch v a updated := by
    intro i sp rd
    unfold updated
    split
    · exact change i sp rd (by assumption)
    rfl
  obtain ⟨src, data⟩ := input updated write
  exact ⟨src.retain scratch, data.retain scratch⟩

structure RoutineArgs (domain : Nat → Prop) (v r : Registers) (slot : Nat) : Prop
    extends CallerRegs v r, MeasureArgs domain v r slot where
  one : r 19 = 1
  more : r 21 = 3

theorem RoutineArgs.measure (args : RoutineArgs domain v r slot) (same : Restores r w) :
    MeasureArgs domain v w slot :=
  ⟨args.stack, args.fields, by rw [same 20 (by decide) rfl]; exact args.base,
    (same 22 (by decide) rfl).trans args.descriptor⟩

structure RoutineState (v : Registers) (slot p : Nat) (wire : List UInt8)
    (st : State) (peak : RoutineDepth.Frames) (a m : RAM) : Prop where
  changes : RoutineChanges v slot a m
  pointer : readLE a 8 (v 12) = p
  flag : readLE a 1 (v 12+468) = 1
  summary : Peaks slot a peak
  reader : ScanState v a st
  valid : Valid wire.length st

theorem RoutineState.advance {after : RAM} {next : State}
    (old : RoutineState v slot p wire st peak a m) (args : RoutineArgs domain v r slot)
    (scan : ScanChanges v z a) (state : ScanState v z next) (ok : Valid wire.length next)
    (written : PeakWrites slot after z) (summary : Peaks slot after (record peak next)) :
    RoutineState v slot p wire next (record peak next) after m := by
  have keep := written.reader args.fields
  have := args.stack.room
  have := args.state
  refine ⟨(old.changes.step scan).store written, (read_same _ _ ?_).trans old.pointer,
    (read_same _ _ ?_).trans old.flag, summary, written.state args.fields state ok, ok⟩
  all_goals
    intro i lo hi
    exact (keep i (by omega) (by omega)).trans (scan i (by omega) (by omega) (by omega))

theorem RoutineState.call (old : RoutineState v slot p wire st peak a m) (input : RoutineInput domain v m slot p addr bytes wire d dir position) :
    Memory domain v p addr bytes wire a ∧ Directory domain v a d p dir (some position) := by
  obtain ⟨src, data⟩ := input.read old.changes
  exact ⟨⟨src, old.pointer⟩, ⟨data, by rw [old.flag]; simp⟩⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
