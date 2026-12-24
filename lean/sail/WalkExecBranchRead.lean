import WalkExecBranchArgs
import WalkExecBranchSlice

/-! Feed the funded IF handler the actual live stack, input and
  constants. A rejected condition reaches the deque cleanup. -/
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
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}

theorem Instruction.branchReply {value : Option (List UInt8)}
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs 0x53 (sel::bs))
    (entry : DequeCaller domain v caller pc) (data : LiveFrames v m cur frames ids)
    (room : ifs frames < 32) (head : cur.rest program = sel::bs) (read : x.Read bs)
    (headers : Headers text bytes 0x1b078 start)
    (code : Conditional.Execution text start reader compact source)
    (constants : SourceOp.Data bytes)
    (resolve : Conditional.Resolve text domain w m source (currentOrdinal v m) sel value) :
    Conditional.BranchReply text domain s w (site+214) m frames.length cur.len
      (x.first cur.len) (x.splitPC cur.len) (x.stop cur.len)
      (value.bind (ReleaseControl.branchTruth sel)) := by
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [head] at input
  obtain ⟨stack, _, _⟩ := step.call.loopStack step.args entry
  have fields : ExecStack w m frames ids :=
    execStackAt (v := execView v) step.call.reader step.call.machine data.stack
  have size : ifs frames + ids.length = frames.length := by
    rw [← data.count, execution_depth]
  have fits : cur.len < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) step.state.driver.bounds.2)
      step.state.driver.data.bytes.small
  obtain ⟨rest, first, second⟩ := read.sizes
  rw [← size]
  apply code.handler headers abi stack _ fits (fields.depth.trans size.symm) fields.count room
    data.limited (step.environment entry constants) resolve step.call.execute _ step.hit input
    first second read.valid
  · have := step.args.sp
    have := step.call.reader
    omega
  unfold poolBase
  omega

theorem Instruction.branchInvalid
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs 0x53 (sel::bs))
    (finish : ExecFinish text site start)
    (reply : Conditional.BranchReply text domain s w (site+214) m n len pos mid stop none) :
    ∃ a, VisitWrites v a m ∧ ThroughFree text domain s v caller pc a site owner false := by
  obtain ⟨a, same, _, back⟩ := reply
  have writes := step.call.branchRead step.args same
  exact ⟨a, writes, step.invalid finish writes back⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
