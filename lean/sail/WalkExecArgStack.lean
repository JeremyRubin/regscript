import WalkExecArgStart
import WalkExecEnter

/-! Carry the outer call frames, stored routine summary, suspended
  readers and IF and REPEAT depths across argument processing. -/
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
variable {first : Nat} {peak : RoutineDepth.Frames}

theorem ArgWrites.spills (writes : ArgWrites v (callee start t) workspace width a m)
    (call : DirectCall v (callee start t) start b)
    (entry : DequeCaller domain v caller pc) (space : RegisterSpace domain v workspace width) :
    WalkSpills v a m := by
  have := call.sp
  intro k h
  exact writes.localByte call.writer entry space k (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem ArgWrites.table (writes : ArgWrites v w workspace width a m) (visit : Writer v w)
    (entry : DequeCaller domain v caller pc) (space : RegisterSpace domain v workspace width) :
    TableIntact v a m := by
  have := visit.stack
  intro k h
  exact writes.localByte visit entry space k (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem TableIntact.target (same : TableIntact v a m) (small : count ≤ 255)
    (target : Callee v m origin program count index first len peak) :
    Callee v a origin program count index first len peak := by
  have := target.number
  refine ⟨target.number, ⟨(read_same _ _ ?_).trans target.measured.repeatCount,
    (read_same _ _ ?_).trans target.measured.branchCount, target.measured.small,
    target.measured.narrow⟩, (read_same _ _ ?_).trans target.pointer,
    (read_same _ _ ?_).trans target.length, target.span⟩
  all_goals
    intro k lo hi
    unfold row at lo hi
    exact same k (.inl (by omega))

theorem ArgWrites.returns (writes : ArgWrites v w workspace width a m) (visit : Writer v w)
    (entry : DequeCaller domain v caller pc) (space : RegisterSpace domain v workspace width)
    (stack : ReturnStack v m fs) : ReturnStack v a fs := by
  have := visit.stack
  have := stack.small
  apply stack.keep
  · exact fun k lo hi => writes.localByte visit entry space k (by omega) (by omega)
      (by omega) (by omega) (by omega)
  intro k lo hi
  unfold returnAddress returnBase at hi
  unfold returnBase at lo
  exact writes.localByte visit entry space k (by omega) (by omega)
    (by omega) (by omega) (by omega)

def Suspended.afterArgs (cur : Suspended) (rest : Bytes) :=
  {cur with pos := cur.len-rest.length}

theorem ArgWrites.depth (writes : ArgWrites v w workspace width a m) (visit : Writer v w)
    (entry : DequeCaller domain v caller pc) (space : RegisterSpace domain v workspace width)
    (shared : SharedDepth v m cur live) : SharedDepth v a (cur.afterArgs rest) live := by
  have := visit.stack
  refine ⟨shared.level, (read_same _ _ ?_).trans shared.loops,
    (read_same _ _ ?_).trans shared.definition, shared.limits⟩
  all_goals
    exact fun k lo hi => writes.localByte visit entry space k
      (by omega) (by omega) (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
