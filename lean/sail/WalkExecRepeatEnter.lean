import WalkExecRepeatWrites

/-! Install the paid REPEAT body at any live control depth. The
  result exposes the shortened reader and its saved parent and
  starts ordinal zero with the active flag set. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}

def Suspended.repeatBody (cur : Suspended) (x : Prefix) :=
  {cur with pos := cur.len-x.rest.length, len := x.stop cur.len, depth := cur.depth+1}

theorem Instruction.repeatEnter
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs 0x50 bs)
    (code : LoopStep text start reader) (finish : ExecFinish text site start)
    (entry : DequeCaller domain v caller pc) (data : LiveFrames v m cur frames ids)
    (limited : ids.length < 4)
    (paid : Admitted text domain s start (site+214) (caller 11+cur.first) cur.len w x
      (repeatPaid w cur.len bs m work x)) :
    ∃ a, ControlWrites v a m ∧ AtLoop text domain s v caller pc a site owner ∧
      ExecutionState domain v a (caller 11) program count addr bytes
        (bodyCost work (VM.units x.width.toNat)) calls (cur.repeatBody x) fs ∧
      LiveFrames v a (cur.repeatBody x) (x.enter cur.len frames ids).frames (0::ids) ∧
      readLE a 1 (v 10+65) = 1 := by
  have small : frames.length < 36 := by
    have := data.count
    have := data.branches
    have := execution_depth frames
    omega
  have fits : cur.len < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) step.state.driver.bounds.2)
      step.state.driver.data.bytes.small
  obtain ⟨abi, _⟩ := step.call.active step.args entry step.state.driver
  obtain ⟨stack, machine, mapped⟩ := step.call.loopStack step.args entry
  let q := repeatPaid w cur.len bs m work x
  have same : ReadStep v q m := step.call.repeatFeeWrites step.args entry
  have before := data.read (f := cur) entry same rfl
  have fields : ExecStack w q frames ids :=
    execStackAt (v := execView v) step.call.reader step.call.machine before.stack
  let outer := q (w 10+64)
  have value : readLE q 1 (w 10+64) = outer.toNat := by
    rw [readLE, readLE, Nat.mul_zero, Nat.add_zero]
  have back := code.enter paid abi stack machine small limited fits fields.depth fields.count
    mapped value
  obtain ⟨_, _, body, _⟩ := paid
  let z := loopPushRAM w cur.len frames.length ids.length x outer q
  have writes : ControlWrites v z m := step.call.repeatPush step.args entry small limited
  have out := step.status (status := 3) (writes.spills entry) back
  have result : Resident w z (x.enter cur.len frames ids) :=
    fields.enter step.call.execute machine small limited fits body.stop body.input.pos value
  have flags : readLE z 1 (w 10+64) = 0 ∧ readLE z 1 (w 10+65) = 1 :=
    loopPushRAM.ordinal machine step.call.execute
  have now : ExecStack w z (x.enter cur.len frames ids).frames (0::ids) :=
    ⟨result.depth, result.loops, result.frames, result.ids, flags.1⟩
  have live : LiveFrames v z (cur.repeatBody x) (x.enter cur.len frames ids).frames (0::ids) := by
    refine ⟨congrArg Nat.succ data.level, execStackAt (w := execView v) step.call.reader.symm
      step.call.machine.symm now, ?_, ?_, limited, ?_,
      fun _ => by rw [← step.call.machine]; exact flags.2⟩
    · have := entry.machine
      have := entry.top
      have := entry.high
      exact (read_same _ _ (fun k lo hi =>
        writes k (by omega) (by omega) (by omega) (by omega))).trans data.definition
    · simp [Prefix.enter, loops, show frames.countP (fun f => f.visitsLeft != 0) = ids.length
        from data.count]
    simpa [Prefix.enter, ifs] using data.branches
  refine ⟨z, writes, out.more finish.status finish.image, ?_, live, ?_⟩
  · apply writes.state (f := cur.repeatBody x) entry step.state (step.repeatCounters entry small limited) rfl
    · exact ⟨Nat.le_add_right _ _, Nat.le_trans (Nat.add_le_add_left body.stop _)
        step.state.driver.bounds.2⟩
    · have limit := result.limit
      rw [step.call.reader] at limit
      exact limit
    · have cursor := result.cursor
      rw [step.call.reader] at cursor
      exact cursor
    exact live.stack.depth.trans live.level.symm
  rw [← step.call.machine]
  exact flags.2

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
