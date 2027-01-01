import WalkExecDirect

/-! Read the execution visitor's RESTORE guard from the current
  control stack. Its outcome depends only on whether a routine
  call is already live. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {cur f : Suspended} {fs gs : List Suspended} {l : Site}
  {b : UInt8} {bs : List UInt8} {calls : UInt32} {live : RoutineDepth.Frames}

theorem DirectCall.call (c : DirectCall v w start b)
    (entry : DequeCaller domain v caller pc) (pool : readLE m 8 (v 10+344) = poolBase v) :
    Batch.Call domain w m (poolBase v) (start+277) := by
  have := c.sp
  have := c.machine
  have := entry.top
  have := entry.low
  have := entry.high
  have := entry.machine
  have := entry.room
  refine ⟨c.fits, by omega, c.link, ?_, by omega,
    fun k lo hi => entry.mapped k (by omega) (by omega), .inr (by omega), ?_⟩
  · unfold Batch.base
    exact fun k lo hi => entry.stack k (by omega) (by omega)
  rw [c.machine]
  exact pool

theorem DirectCall.guard (c : DirectCall v w start b) (entry : DequeCaller domain v caller pc)
    (shared : SharedDepth v m cur live) (stack : ReturnStack v m fs) :
    Batch.GuardReads domain w m (poolBase v) ∧ (Batch.allowed w m (poolBase v) ↔ fs = []) := by
  have := c.sp
  have := c.reader
  have := entry.low
  have := entry.top
  have := entry.fits 2
  constructor
  · unfold poolBase
    exact ⟨⟨by omega, fun k lo hi => entry.stack k (by omega) (by omega), .inr (by omega)⟩,
      fun _ => ⟨by omega, fun k lo hi => entry.stack k (by omega) (by omega), .inr (by omega)⟩⟩
  rw [Batch.allowed, Batch.inDefinition, c.reader, Batch.callCount]
  change readLE m 1 (v 2+10556) = 0 ∧ readLE m 4 (v 2+10032) = 0 ↔ _
  rw [shared.definition, stack.count, List.length_eq_zero_iff, eq_self, true_and]

theorem DirectCall.first (c : DirectCall v w start b) (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs)
    (shared : SharedDepth v m cur live) (kind : IsCall b) (allowed : b = 0x5e → fs = []) :
    Batch.First domain w m (poolBase v) (start+277) := by
  refine ⟨c.call entry state.data.pool, ?_, ?_⟩
  · rw [c.byte]; rcases kind with rfl|rfl|rfl <;> decide
  intro restore
  obtain ⟨fields, guard⟩ := c.guard entry shared state.stack
  exact ⟨fields, guard.mpr (allowed (UInt8.toNat_inj.mp (c.byte.symm.trans restore)))⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
