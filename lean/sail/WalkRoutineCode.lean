import WalkPreflightInit
import RegScript.ReleaseScanDepth

/-! The routine scan updates two high-water marks. The compiler
  compares sign-extended words and skips each store independently. -/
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

def comparePeak (site old : Nat) (w : Registers) : Trace :=
  if old ≥ w 10 then .tail (address (site+1)) w else .tail (address site) w

structure StorePeak (code : List Insn) (here offset : Nat) : Prop where
  store : ∀ op w, runSegment code op 1 here w =
    .write 4 (op.plus (w 22) offset) (op.low (w 10)) (.tail (address (here+1)) w)

structure Measure (code : List Insn) (site : Nat) : Prop where
  repeatCount : ∀ op w, runSegment code op 3 (site+8) w =
    .read 4 (op.plus (w 20) 1296) fun n =>
    .read 4 (op.plus (w 22) 16) fun peak =>
      let t := put (put w 10 (op.signed 32 n)) 11 (op.signed 32 peak)
      comparePeak (site+11) (t 11) t
  storeRepeat : StorePeak code (site+11) 16
  branchCount : ∀ op w, runSegment code op 4 (site+12) w =
    .read 4 (op.plus (w 20) 1292) fun n =>
    .read 4 (op.plus (w 22) 20) fun peak =>
      let t := put (put w 11 (op.signed 32 n)) 12 (op.signed 32 peak)
      let t := put t 10 (op.subWord (t 11) (w 10))
      comparePeak (site+16) (t 12) t
  storeBranch : StorePeak code (site+16) 20

structure RoutineLoop (code : List Insn) (site start : Nat) : Prop
    extends Invoke code site start, Measure code site where
  more : ∀ w, runSegment code rv 1 (site+7) w =
    if w 10 ≠ w 21 then .tail (address (site+22)) w else .tail (address (site+8)) w
  nested : ∀ w, runSegment code rv 1 (site+17) w =
    if w 11 ≠ 0 then .tail (address site) w else .tail (address (site+18)) w
  pending : ∀ op w, runSegment code op 3 (site+18) w =
    .read 8 (op.plus (w 20) 840) fun len =>
    .read 8 (op.plus (w 20) 848) fun pos =>
      let t := put (put w 10 len) 11 pos
      if pos < len then .tail (address site) t else .tail (address (site+21)) t
  done : ∀ w, runSegment code rv 1 (site+21) w = .tail (address (site-21)) w
  final : ∀ w, runSegment code rv 1 (site+22) w =
    if w 10 = w 19 then .tail (address (site-21)) w else .tail (address (site+23)) w
  early : ∀ w, runSegment code rv 1 (site+23) w = .tail (address (site+59)) w

structure RoutineCode (code : List Insn) (site start : Nat) : Prop
    extends RoutineLoop code site start where
  init : ∀ op w, runSegment code op 8 (site-8) w =
    initTrace op (w 20) (w 10) (w 11) (w 19)
      (.write 8 (op.plus (w 22) 16) 0 <|
      if w 11 = 0 then .tail (address (site-21)) w else .tail (address site) w)

def PeakWrites (slot : Nat) (a m : RAM) : Prop :=
  ∀ i, i < slot+16 ∨ slot+24 ≤ i → a i = m i

theorem PeakWrites.trans (second : PeakWrites slot z a) (first : PeakWrites slot a m) :
    PeakWrites slot z m := fun i h => (second i h).trans (first i h)

structure Peaks (slot : Nat) (m : RAM) (peak : RoutineDepth.Frames) : Prop where
  repeatCount : readLE m 4 (slot+16) = peak.loops
  branchCount : readLE m 4 (slot+20) = peak.branches
  small : peak.loops ≤ 4
  narrow : peak.branches ≤ 32

def record (peak : RoutineDepth.Frames) (st : State) : RoutineDepth.Frames :=
  ⟨max peak.loops (loops st.frames), max peak.branches (ifs st.frames)⟩

theorem Peaks.keep (h : Peaks slot m peak) (fields : Region domain v 8 (slot+16))
    (same : ScanChanges v a m) : Peaks slot a peak :=
  ⟨(read_same _ _ fun i lo hi => fields.keep same i (by omega) (by omega)).trans h.repeatCount,
    (read_same _ _ fun i lo hi => fields.keep same i (by omega) (by omega)).trans h.branchCount,
    h.small, h.narrow⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
