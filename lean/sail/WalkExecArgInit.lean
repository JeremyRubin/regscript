import WalkExecArgCall

/-! Register header facts immediately after the thirty-byte length
  clear. Fresh backing must be separate from the existing workspace
  as well as the machine and the driver's stack. -/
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
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st final : ReleaseMachine.State}
variable {first : Nat} {peak : RoutineDepth.Frames} {answer : Option ReleaseMachine.State}

structure EmptyRegisters (v : Registers) (m : RAM) (workspace width : Nat) : Prop where
  pointer : readLE m 8 (v 10) = workspace
  size : readLE m 4 (workspace+3076) = width
  lengths : ∀ k, workspace+1036 ≤ k → k < workspace+1066 → m k = 0
  masks : readLE m 4 (v 2+10056) = 0

theorem EmptyRegisters.afterScan
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width) (header : ArenaHeader m workspace slots width)
    (writes : LocalWrites v a (arenaReference v caller m program work))
    (clear : readLE a 4 (v 2+10056) = 0) :
    EmptyRegisters v (clearLengths a workspace) workspace width := by
  refine ⟨(read_same _ _ ?_).trans (input.afterScan writes),
    (space.afterScan header writes).cell, ?_, (read_same _ _ ?_).trans clear⟩
  · exact fun k lo hi => clearLengths.machine space k lo (by omega)
  · intro k lo hi
    rw [clearLengths, Link.fillBytes, if_pos (by omega)]
    rfl
  exact fun k lo hi => clearLengths.stack space k (by omega) (by omega)

theorem EmptyRegisters.keep (empty : EmptyRegisters v m workspace width)
    (machine : ∀ k, v 10 ≤ k → k < v 10+8 → a k = m k)
    (storage : ∀ k, workspace+1036 ≤ k → k < workspace+3080 → a k = m k)
    (flags : ∀ k, v 2+10056 ≤ k → k < v 2+10060 → a k = m k) :
    EmptyRegisters v a workspace width :=
  ⟨(read_same _ _ machine).trans empty.pointer,
    (read_same _ _ fun k lo hi => storage k (by omega) (by omega)).trans empty.size,
    fun k lo hi => (storage k lo (by omega)).trans (empty.lengths k lo hi),
    (read_same _ _ flags).trans empty.masks⟩

theorem EmptyRegisters.allocate {zero : Bool} {contents : RAM}
    (empty : EmptyRegisters v m workspace width)
    (space : ArenaSpace domain v workspace slots width)
    (fresh : OutsideDeque v p size) (apart : AwayFromWorkspace workspace slots width p size) :
    EmptyRegisters v (allocationRAM m zero p size contents) workspace width := by
  have := space.headerSize
  have := fresh.1
  have := fresh.2
  unfold AwayFromWorkspace at apart
  apply empty.keep
  all_goals exact fun k lo hi => allocationRAM.outside (by omega)

theorem EmptyRegisters.initialize (empty : EmptyRegisters v m workspace width)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width) (small : count ≤ 255) :
    EmptyRegisters v (firstRAM v m workspace count storage p n) workspace width := by
  have := space.headerSize
  have := space.safe.1
  have := space.safe.2
  have := entry.top
  have := entry.machine
  have := entry.high
  apply empty.keep
  all_goals
    intro k lo hi
    unfold firstRAM
    rw [execRAM.keep (by omega) (by omega)]
    exact storageRAM.keep (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
