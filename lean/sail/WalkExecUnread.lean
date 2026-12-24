import WalkExecReservedRun

/-! When the current range still has unread bytes the return driver
  cannot pop the caller. The same reasoning works at any stack depth. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count first len : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {l : Site} {live peak : RoutineDepth.Frames}
variable {w t r u : Registers} {a : RAM} {kind : UInt8} {bs : List UInt8}
  {policy take fuel : Nat}
variable {x : UInt8} {length pos : Nat}
variable {z : RAM} {f : Suspended}

theorem ReadStep.trans (later : ReadStep v z a) (first : ReadStep v a m) : ReadStep v z m :=
  fun k sp cursor fee => (later k sp cursor fee).trans (first k sp cursor fee)

theorem ReadStep.control (same : ReadStep v a m) (entry : DequeCaller domain v caller pc)
    (shared : SharedDepth v m cur live) (depth : f.depth = cur.depth) :
    SharedDepth v a f live := by
  have := entry.machine
  have := entry.top
  have := entry.high
  refine ⟨depth.trans shared.level, (read_same _ _ ?_).trans shared.loops,
    (read_same _ _ ?_).trans shared.definition, shared.limits⟩
  all_goals exact fun k lo hi => same k (by omega) (by omega) (by omega)

theorem DriverState.unread
    (state : DriverState domain v m (caller 11) program count cur fs) :
    (cur.rest program).length = cur.len-cur.pos :=
  CSource.Reader.unread_length (state.data.source state.bounds).live

theorem AtLoop.unread (loop : AtLoop text domain s v caller pc m site owner)
    (driver : DriverCode text site start l) (entry : DequeCaller domain v caller pc)
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs)
    (more : cur.pos < cur.len) :
    AtWalk text domain s v caller pc m site start owner program count addr bytes work calls cur fs := by
  refine ⟨?_, state⟩
  cases fs with
  | nil => exact loop.noCalls driver.entry driver.image entry state.driver.stack.count
  | cons f fs =>
    have checked := loop.inspect driver.entry driver.check driver.image entry state.driver.stack
    rw [if_neg (mt state.driver.ready.mp (fun h => Nat.ne_of_lt more h.1))] at checked
    exact checked

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
