import WalkExecCallData

/-! A completed argument list either returns INVALID without pushing
  or enters the selected callee with a matching deeper driver stack.
  The shared IF and REPEAT stack remains in place in either case. -/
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
variable {first len backPC : Nat}

theorem SharedDepth.push (shared : SharedDepth v m cur live) (rd : w 11 = v 2+10088)
    (small : n < 255) :
    SharedDepth v (pushRAM v w m n cur p len) (calleeReader cur first len) live := by
  have := returnAddress.bound (v := v) small
  exact ⟨shared.level,
    (read_same _ _ (fun k lo hi => pushRAM.keep rd (by omega) (by omega) (by omega))).trans shared.loops,
    (read_same _ _ (fun k lo hi =>
      pushRAM.keep rd (by omega) (by omega) (by omega))).trans shared.definition, shared.limits⟩

def AfterCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers) (backPC : Nat)
    (m : RAM) (origin : Nat) (program : List UInt8) (count : Nat)
    (cur : Suspended) (fs : List Suspended) (live peak : RoutineDepth.Frames) (first len : Nat) :=
  if Batch.admitted fs.length count live peak then
    let a := pushRAM v w m fs.length cur (origin+first) len
    Batch.CallResult text domain s w backPC a true ∧
      DriverState domain v a origin program count (calleeReader cur first len)
        (suspendedCaller w cur::fs) ∧
      SharedDepth v a (calleeReader cur first len) live
  else Batch.CallResult text domain s w backPC m false

theorem Visitor.invoke (visit : Visitor v w) (entry : DequeCaller domain v caller pc)
    (run : Batch.Invoke text l)
    (hit : Batch.InCall text domain s w t backPC (poolBase v) (row v id) m (l.start+97))
    (state : DriverState domain v m origin program count cur fs)
    (shared : SharedDepth v m cur live) (target : Callee v m origin program count id first len peak) :
    AfterCall text domain s v w backPC m origin program count cur fs live peak first len := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have flag : Batch.inDefinition w m = 0 := by
    rw [Batch.inDefinition, visit.reader]
    exact shared.definition
  have above : poolBase v+1876 ≤ w 10 := by rw [visit.machine, poolBase]; omega
  have result := run.run hit (visit.invocation entry state shared target)
    (visit.snapshot entry state shared) (visit.target entry state target) above visit.mode flag
  unfold AfterCall
  split
  · rename_i pass
    rw [if_pos pass, ← shared.level] at result
    have small : fs.length < 255 := Nat.lt_of_lt_of_le pass.1 state.data.directory.small
    have depth : cur.depth < 256 := by have := shared.limits; rw [shared.level]; omega
    exact ⟨result, state.push entry visit.reader small depth target.span, shared.push visit.reader small⟩
  rename_i fail
  rw [if_neg fail] at result
  exact result

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
