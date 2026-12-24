import WalkExecPushState

/-! Discharge the visitor's call preconditions with the concrete
  deque layout. Both a walk header and a batch continuation use the
  same reader and pool but have different incoming stack pointers. -/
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

variable {cur f : Suspended} {fs : List Suspended} {l : Site}
  {id : Nat} {live peak : RoutineDepth.Frames}
variable {first len : Nat}

structure Visitor (v w : Registers) : Prop where
  stack : w 2 ≤ v 2
  machine : w 10 = v 10
  reader : w 11 = v 2+10088
  mode : w 13 = 0

structure SharedDepth (v : Registers) (m : RAM) (cur : Suspended) (live : RoutineDepth.Frames) :
    Prop where
  level : cur.depth = live.loops+live.branches
  loops : readLE m 4 (v 2+10552) = live.loops
  definition : readLE m 1 (v 2+10556) = 0
  limits : live.loops ≤ 4 ∧ live.branches ≤ 32

structure Callee (v : Registers) (m : RAM) (origin : Nat) (program : List UInt8)
    (count id first len : Nat) (peak : RoutineDepth.Frames) : Prop where
  number : id < count
  measured : Peaks (row v id) m peak
  pointer : readLE m 8 (row v id) = origin+first
  length : readLE m 8 (row v id+8) = len
  span : first+len ≤ program.length

theorem Visitor.invocation (visit : Visitor v w) (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs)
    (shared : SharedDepth v m cur live) (target : Callee v m origin program count id first len peak) :
    Batch.Invocation domain w m (poolBase v) (row v id) fs.length count live peak := by
  have := state.data.directory.small
  have := target.number
  have := entry.low
  have := entry.top
  have := entry.fits 2
  have := entry.machine
  have := entry.room
  have := visit.machine
  have := visit.reader
  refine ⟨by omega, fun k lo hi => entry.mapped k (by omega) (by omega), by omega, ?_, ?_, ?_,
    ?_, ?_, ?_, state.stack.count, state.data.directory.size,
    ⟨state.stack.small, state.data.directory.small⟩, ?_, ?_, target.measured.repeatCount,
    target.measured.branchCount, shared.limits.1, shared.limits.2, target.measured.small,
    target.measured.narrow⟩
  · exact fun k lo hi => entry.stack k (by omega) (by omega)
  · unfold poolBase; omega
  · unfold poolBase; exact fun k lo hi => entry.stack k (by omega) (by omega)
  · unfold row; omega
  · unfold row; exact fun k lo hi => entry.stack k (by omega) (by omega)
  · rw [visit.machine]; exact state.data.pool
  · rw [visit.reader]; exact shared.loops
  rw [visit.reader]; exact state.depth.trans shared.level

theorem Visitor.snapshot (visit : Visitor v w) (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs)
    (shared : SharedDepth v m cur live) :
    Batch.Snapshot domain w m origin cur.first cur.len cur.pos (live.loops+live.branches) := by
  have := state.data.bytes.small
  have := state.bounds.1
  have := state.bounds.2
  have := shared.limits
  have := entry.low
  have := entry.top
  have := entry.fits 2
  have := entry.machine
  have := entry.room
  have := visit.machine
  have := visit.reader
  refine ⟨by omega, fun k lo hi => entry.mapped k (by omega) (by omega), by omega,
    fun k lo hi => entry.stack k (by omega) (by omega), ?_, ?_, ?_, ?_, by omega⟩
  · rw [visit.machine]; exact state.data.programBase
  · rw [visit.reader]; exact state.current.pointer
  · rw [visit.reader]; exact state.current.length
  rw [visit.reader]; exact state.current.position

theorem Visitor.target (visit : Visitor v w) (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs)
    (callee : Callee v m origin program count id first len peak) (fits : fs.length < count) :
    Batch.Target w m (poolBase v) (row v id) (returnBase v) fs.length (origin+first) len := by
  have := state.data.directory.small
  have := callee.number
  have := entry.top
  have := entry.fits 2
  have := visit.stack
  have := visit.reader
  refine ⟨?_, ?_, ?_, ?_, ?_, state.stack.table, callee.pointer, callee.length⟩
  all_goals simp only [poolBase, returnBase, row]; omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
