import WalkExecWriteSpace

/-! Recover the pool, shadow and workspace fields from the concrete
  deque frame. Reads of the two register masks are separate from
  the stable pointers and cell width. -/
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

structure RegisterFields (v : Registers) (m : RAM) (workspace width : Nat) : Prop where
  pool : readLE m 8 (v 10+352) = poolBase v
  shadow : readLE m 8 (v 2+10048) = v 2+10560
  pointer : readLE m 8 (v 10) = workspace
  size : readLE m 4 (workspace+4056) = width

structure RegisterSpace (domain : Nat → Prop) (v : Registers) (workspace width : Nat) : Prop
    extends WriteSpace domain v where
  roomEnd : workspace+(4080+15*width) ≤ 2^64
  mapped : Mapped domain (4080+15*width) workspace
  away : OutsideWrite v workspace (4080+15*width)
  bound : 0 < width ∧ width ≤ 520

theorem ArenaSpace.registerSpace (arena : ArenaSpace domain v workspace slots width)
    (space : WriteSpace domain v) (safe : OutsideWrite v workspace (4080+15*width)) :
    RegisterSpace domain v workspace width := by
  have room := arena.room
  unfold workspaceSize at room
  exact ⟨space, by omega, fun k lo hi => arena.mapped k lo (by unfold workspaceSize; omega), safe, arena.widthBound⟩

theorem Writer.resident (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : RegisterSpace domain v workspace width) (fields : RegisterFields v m workspace width)
    (sp : t 2+176 = w 2) : CellWrite.Resident domain t m (v 10) workspace width := by
  have := visit.stack
  have := entry.top
  have := entry.high
  have := entry.machine
  have := entry.room
  exact ⟨⟨by omega, fun k lo hi => entry.mapped k (by omega) (by omega), .inr (by omega),
    fields.pointer⟩, visit.region sp space.roomEnd space.mapped space.away, fields.size,
    space.bound.1, space.bound.2⟩

theorem Writer.shadow (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (fields : RegisterFields v m workspace width) (sp : t 2+176 = w 2)
    (flags : readLE m 2 (v 2+10058) = dirty) :
    CellWrite.Shadow domain t m (v 10) (poolBase v) (v 2+10560) dirty := by
  have := visit.stack
  have := entry.top
  have := entry.high
  have := entry.machine
  have := entry.room
  have := entry.low
  unfold poolBase
  refine ⟨⟨by omega, ?_, .inr (by omega)⟩, ⟨by omega, ?_, .inr (by omega), fields.shadow⟩,
    ⟨by omega, ?_, .inr (by omega), fields.pool⟩, ⟨by omega, ?_, .inr (by omega), flags⟩,
    .inl (by omega), .inr (by omega)⟩
  · exact fun k lo hi => entry.stack k (by omega) (by omega)
  · exact fun k lo hi => entry.stack k (by omega) (by omega)
  · exact fun k lo hi => entry.mapped k (by omega) (by omega)
  exact fun k lo hi => entry.stack k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
