import WalkRoutineCode

/-! The summary occupies two adjacent words in the routine descriptor.
  Stores to these words preserve the reader and every live frame. -/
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

theorem PeakWrites.reader (same : PeakWrites slot a m)
    (fields : Region domain v 8 (slot+16)) :
    ∀ i, v 12 ≤ i → i < v 12+472 → a i = m i := by
  have := fields.state
  exact fun i lo hi => same i (by omega)

theorem PeakWrites.state (same : PeakWrites slot a m)
    (fields : Region domain v 8 (slot+16))
    (input : ScanState v m st) (ok : Valid wire.length st) : ScanState v a st := by
  have keep := same.reader fields
  have depth : st.frames.length ≤ 36 := by
    have count := count_depth st.frames
    have : ifs st.frames ≤ 32 ∧ loops st.frames ≤ 4 := ok.2.2
    omega
  refine ⟨(read_same _ _ ?_).trans input.cursor, (read_same _ _ ?_).trans input.limit,
    (read_same _ _ ?_).trans input.depth, (read_same _ _ ?_).trans input.loops,
    input.frames.keep ?_⟩
  all_goals exact fun i lo hi => keep i (by omega) (by omega)

structure MeasureArgs (domain : Nat → Prop) (v w : Registers) (slot : Nat) : Prop where
  stack : Stack domain v
  fields : Region domain v 8 (slot+16)
  base : w 20+832 = v 12
  descriptor : w 22 = slot

theorem MeasureArgs.kept (h : MeasureArgs domain v w slot) (abi : Preserved w t) :
    MeasureArgs domain v t slot :=
  ⟨h.stack, h.fields, by rw [abi 20 rfl]; exact h.base, (abi 22 rfl).trans h.descriptor⟩

theorem MeasureArgs.field (h : MeasureArgs domain v w slot)
    (offset : Nat) (bound : offset ≤ 468) :
    rv.plus (w 20) (832+offset) = v 12+offset := by
  have := h.base
  have := h.stack.room
  have fits : w 20+(832+offset) < 2^64 := by omega
  exact (Nat.mod_eq_of_lt fits).trans (by omega)

theorem MeasureArgs.dest (h : MeasureArgs domain v w slot)
    (offset : Nat) (lo : 16 ≤ offset) (hi : offset ≤ 20) :
    rv.plus (w 22) offset = slot+offset ∧ Mapped domain 4 (slot+offset) := by
  have := h.fields.fits
  rw [h.descriptor]
  exact ⟨Nat.mod_eq_of_lt (by omega), fun i a b => h.fields.mapped i (by omega) (by omega)⟩

theorem smallSigned {n : Nat} (small : n ≤ 36) : rv.signed 32 n = n :=
  if_pos (show n < 2^31 by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
