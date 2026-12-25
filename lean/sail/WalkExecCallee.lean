import WalkExecCallStream
import WalkExecFailure
import WalkExecDepleted

/-! Follow the driver into a nonempty callee. If the last argument
  consumed the balance, execution stops on the callee's first
  dispatch debit. The caller may itself be a nested routine. -/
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

theorem AtWalk.depleted
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (code : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc)
    (more : cur.pos < cur.len) (empty : work.remaining.toNat = 0) :
    FailedRange text domain s v caller pc m site owner := by
  obtain ⟨⟨fuel,w,⟨_, steps, ready, ram⟩, args, frame, call⟩, state⟩ := walk
  obtain ⟨abi, reader⟩ := call.active args entry state.driver
  have length : (cur.rest program).length = cur.len-cur.pos :=
    CSource.Reader.unread_length (state.driver.data.source state.driver.bounds).live
  cases head : cur.rest program with
  | nil => rw [head, List.length_nil] at length; omega
  | cons b bs =>
    rw [head] at reader
    obtain ⟨meter, ptr⟩ := state.budget.meter (b := b) (bs := bs) entry call args abi
    have := entry.machine
    have := entry.room
    have := call.machine
    have result := debitCode.packed code.image code.push code.pop ready ram abi reader
      (by omega) (fun k lo hi => entry.mapped k (by omega) (by omega)) ptr
      (by unfold poolBase; omega) call.execute meter
    rw [Charged, if_pos empty] at result
    obtain ⟨_, t, same, value, _, run, hit, covered⟩ := result
    let a := consumed w cur.len b bs m
    have next : Link.AtPC text domain s (fuel+29) (site+214) t a :=
      ⟨_, steps.append run, hit, covered⟩
    have held : Restores w t := fun i _ free => same i free
    have writes := (call.consume args entry state.driver head).1
    have out : AtStatus text domain s v caller pc a site owner 0 :=
      ⟨_, _, next, args.restored held next, (frame.steady (.ofRestores held)).keepAboveReturns
        (fun k lo _ => writes k (by omega) (by omega)), call.toExecRegs.after held, value⟩
    have cleanup := out.failed code.status code.image (by decide) (by decide)
    exact ⟨_, writes.range, cleanup.free code.status code.exit code.image⟩

theorem Entered.walk
    (run : Entered text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live peak b first len)
    (entry : DequeCaller domain v caller pc) (nonempty : 0 < len)
    (admitted : Batch.admitted fs.length count live peak) :
    ∃ a, TableIntact v a m ∧ KeepsStream v a m ∧ SharedDepth v a (calleeReader cur first len) live ∧
      AtWalk text domain s v caller pc a site start owner program count addr bytes work calls
        (calleeReader cur first len) ({cur with batch := decide (b = 0x5d)}::fs) := by
  rw [Entered, if_pos admitted] at run
  obtain ⟨w, call, intact, state, shared, _, driven⟩ := run
  have active : (calleeReader cur first len).pos ≠ (calleeReader cur first len).len :=
    Nat.ne_of_lt nonempty
  rw [drive, if_neg (fun h => active h.1)] at driven
  obtain ⟨a, writes, next, step⟩ := driven
  have small := Nat.lt_of_lt_of_le admitted.1 state.driver.data.directory.small
  refine ⟨a, writes.table.trans intact, ?_, writes.control shared state.driver.depth next.depth,
    step, state.driven entry writes next⟩
  exact fun {_ _} h => writes.stream entry (pushRAM.stream entry call.reader small h)

theorem Entered.depleted
    (run : Entered text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live peak b first len)
    (code : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc) (nonempty : 0 < len)
    (empty : work.remaining.toNat = 0) :
    ∃ a, ThroughFree text domain s v caller pc a site owner false := by
  by_cases admitted : Batch.admitted fs.length count live peak
  · obtain ⟨_, _, _, _, walk⟩ := run.walk entry nonempty admitted
    obtain ⟨z, _, done⟩ := walk.depleted code debitCode entry nonempty empty
    exact ⟨z, done⟩
  rw [Entered, if_neg admitted] at run
  exact ⟨_, run⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
