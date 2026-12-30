import WalkExecCallRun
import WalkExecDriveRun

/-! Join the inlined call to the continuation of rs_batch_visit in the
  deque driver. A rejected call follows the same owner cleanup as
  an invalid ID. Success may immediately unwind empty callees. -/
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
variable {first len : Nat} {calls : UInt32}

structure BatchCaller (domain : Nat → Prop) (v w caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) : Prop where
  args : TableArgs domain v w
  frame : DequeFrame domain v w caller pc m
  regs : ExecRegs v w owner
  call : BatchCall v w site

theorem BatchCaller.visitor (c : BatchCaller domain v w caller pc m site owner) :
    Visitor v w :=
  ⟨Nat.le_of_eq c.args.sp, c.call.machine, c.call.reader, c.call.execute⟩

theorem BatchCaller.returned {ok : Bool} (c : BatchCaller domain v w caller pc m site owner)
    (out : Batch.CallResult text domain s w (site+264) a ok)
    (spills : ∀ k, v 2+22472 ≤ k → k < v 2+22576 → a k = m k) :
    ∃ t, Driver text domain s v t caller pc a owner (site+264) ∧ t 10 = ok.toNat := by
  obtain ⟨_, t, saved, result, hit⟩ := out
  have held : Restores w t := fun i _ h => saved i h
  exact ⟨t, ⟨⟨_, hit⟩, c.args.restored held hit,
    (c.frame.steady (.ofRestores held)).keepAboveReturns spills, c.regs.after held⟩, result⟩

def Continued (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (origin : Nat)
    (program : List UInt8) (count : Nat) (cur : Suspended) (fs : List Suspended)
    (live peak : RoutineDepth.Frames) (first len : Nat) :=
  if Batch.admitted fs.length count live peak then
    Driven text domain s v caller pc (pushRAM v w m fs.length cur (origin+first) len)
      site start owner l origin program count
      (drive program count ({cur with batch := true}::fs) (calleeReader cur first len))
  else ThroughFree text domain s v caller pc m site owner false

theorem BatchCaller.resume (c : BatchCaller domain v w caller pc m site owner)
    (code : DriverCode text site start l) (entry : DequeCaller domain v caller pc)
    (out : AfterCall text domain s v w (site+264) m origin program count cur fs live peak first len) :
    Continued text domain s v w caller pc m site start owner l origin program count
      cur fs live peak first len := by
  unfold Continued
  unfold AfterCall at out
  split
  · rename_i pass
    rw [if_pos pass] at out
    obtain ⟨result, state, _⟩ := out
    have small : fs.length < 255 := by
      have := state.stack.small
      simp only [List.length_cons] at this
      omega
    obtain ⟨_, driver, one⟩ := c.returned result
      (fun _ lo _ => pushRAM.spills c.call.reader small lo)
    have step := (driver.continued code.batch code.image one).run code entry state
    simpa only [suspendedCaller, c.call.kind, decide_true] using step
  rename_i fail
  rw [if_neg fail] at out
  obtain ⟨_, driver, zero⟩ := c.returned out (fun _ _ _ => rfl)
  exact driver.rejected code.batch code.image code.status code.exit (by rw [zero]; decide)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
