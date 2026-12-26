import WalkExecInstruction
import WalkExecEmptyResult

/-! Finish main after any number of executed instructions. The
  receipt and stream counters here are read before calling free.
  Caller return still uses the usual ABI contract. -/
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

theorem AtWalk.complete {length pos : Nat}
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur [])
    (code : ExecFinish text site start) (entry : DequeCaller domain v caller pc)
    (endPos : cur.pos = cur.len) (outer : cur.depth = 0)
    (stream : StreamCounters v m length pos) :
    ∃ a, ExecBudget v a work calls ∧ StreamCounters v a length pos ∧ LocalWrites v a m ∧
      ThroughFree text domain s v caller pc a site owner (decide (pos = length)) := by
  obtain ⟨⟨fuel,w,⟨_, steps, ready, ram⟩, args, frame, call⟩, state⟩ := walk
  obtain ⟨abi, reader⟩ := call.active args entry state.driver
  have lengthEq : (cur.rest program).length = cur.len-cur.pos :=
    CSource.Reader.unread_length (state.driver.data.source state.driver.bounds).live
  rw [List.length_eq_zero_iff.mp (lengthEq.trans (by omega))] at reader
  have := entry.top
  have := entry.low
  have := entry.fits 2
  have := args.sp
  have := call.reader
  have done : Outermost domain w m := by
    refine ⟨by omega, fun k lo hi => entry.stack k (by omega) (by omega), .inr (by omega), ?_⟩
    rw [call.reader]
    exact state.driver.depth.trans outer
  obtain ⟨t, same, result, _, run, hit, mem⟩ := code.exhausted.finish code.image code.push code.pop
    ready ram abi reader done
  have next : Link.AtPC text domain s (fuel+20) (site+214) t (saved w m) :=
    ⟨_, steps.append run, hit, mem⟩
  have held : Restores w t := fun i _ free => same i free
  have writes : LocalWrites v (saved w m) m := by
    intro k out
    apply Spill.untouched_byte
    intro x present
    have := spills x present
    unfold base
    omega
  have status : AtStatus text domain s v caller pc (saved w m) site owner 1 :=
    ⟨_, _, next, args.restored held next,
      (frame.steady (.ofRestores held)).keepSpills (fun k lo _ => writes k (by omega)),
      call.toExecRegs.after held, result⟩
  have := entry.high
  have := entry.machine
  have kept : StreamCounters v (saved w m) length pos :=
    stream.keep (fun k lo hi => writes k (by omega))
  exact ⟨_, state.budget.keep (fun k lo hi => writes k (by omega)), kept, writes,
    (status.complete code.status code.image entry kept).free code.status code.exit code.image⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
