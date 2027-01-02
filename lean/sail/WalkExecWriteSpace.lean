import WalkExecLiteral
import BatchWriteResume
import CellWriteExternal

/-! The direct visitor sits below a 112-byte walk frame. The resumed
  visitor starts at the driver's stack pointer. Reserve the additional
  48 bytes for write_cell in either case. -/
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

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}

structure WriteSpace (domain : Nat → Prop) (v : Registers) : Prop where
  room : 336 ≤ v 2
  extra : Mapped domain 48 (v 2-336)

def OutsideWrite (v : Registers) (p n : Nat) :=
  p+n ≤ v 2-4016 ∨ v 2+22576 ≤ p

structure Writer (v w : Registers) : Prop extends Visitor v w where
  fits : ∀ i, w i < 2^64
  low : v 2 ≤ w 2+112

theorem DirectCall.writer (call : DirectCall v w start b) : Writer v w :=
  ⟨call.toVisitor, call.fits, Nat.le_of_eq call.sp.symm⟩

theorem Writer.stackFrame (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : WriteSpace domain v)
    (arg : Batch.AtWrite text domain s l cell w backPC (poolBase v) index (row v id.toNat) p n m t) :
    CellWrite.Stack domain t (l.start+95) := by
  have := space.room
  have := visit.low
  have := visit.stack
  apply arg.stack visit.fits (by omega)
  intro k lo hi
  by_cases old : v 2-4016 ≤ k
  · exact entry.stack k old (by omega)
  exact space.extra k (by omega) (by omega)

theorem Writer.request (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : WriteSpace domain v)
    (arg : Batch.AtWrite text domain s l cell w backPC (poolBase v) index (row v id.toNat) p n m t)
    (small : index < 15) (bound : n ≤ 520) (pool : readLE m 8 (v 10+344) = poolBase v)
    (flags : readLE m 2 (v 2+10056) = mask) :
    CellWrite.Request domain t (l.start+95) m (v 10) (poolBase v) index p n mask := by
  have := arg.active.frame.top
  have := visit.stack
  have := entry.top
  have := entry.high
  have := entry.machine
  have := entry.room
  have := space.room
  refine ⟨visit.stackFrame entry space arg, arg.machine.trans visit.machine, arg.register,
    arg.pointer, arg.length, small, bound, ⟨by omega, ?_, .inr (by omega), pool⟩,
    by unfold poolBase; omega, ?_⟩
  · exact fun k lo hi => entry.mapped k (by omega) (by omega)
  unfold poolBase
  exact ⟨by omega, fun k lo hi => entry.stack k (by omega) (by omega), .inr (by omega), flags⟩

theorem Writer.region (visit : Writer v w) (sp : t 2+176 = w 2)
    (room : p+n ≤ 2^64) (mapped : Mapped domain n p) (away : OutsideWrite v p n) :
    CellWrite.Region domain t p n := by
  have := visit.stack
  have := visit.low
  unfold OutsideWrite at away
  exact ⟨room, mapped, by unfold CellWrite.base; omega⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
