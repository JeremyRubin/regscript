import WalkExecInstruction
import WalkLoopRun

/-! Derive the REPEAT handler's memory contract from the current
  walk. The two byte reads touch only the live cursor and scratch. -/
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

theorem ExecCall.loopStack (call : ExecCall v w site owner)
    (args : TableArgs domain v w) (entry : DequeCaller domain v caller pc) :
    WalkBatch.Stack domain w ∧ Ordinals w ∧ Mapped domain 1 (w 10+64) := by
  have := args.sp
  have := call.reader
  have := call.machine
  have := entry.machine
  have := entry.low
  have := entry.top
  have := entry.high
  have := entry.room
  exact ⟨⟨by omega, fun k lo hi => entry.stack k (by omega) (by omega), .inr (by omega)⟩,
    ⟨by omega, .inr (by omega), .inr (by omega)⟩,
    fun k lo hi => entry.mapped k (by omega) (by omega)⟩

theorem ExecCall.loopRead (call : ExecCall v w site owner)
    (args : TableArgs domain v w) (entry : DequeCaller domain v caller pc) :
    VisitWrites v (loopRAM w len bs m) m := by
  have := args.sp
  have := call.reader
  have := entry.low
  have baseEq : WalkBatch.base w+112 = v 2 := by unfold WalkBatch.base; omega
  intro k local_ cursor
  rw [loopRAM, localByte.outside k (by omega) (by omega), localByte.outside k (by omega) (by omega)]

theorem Instruction.repeatMeter
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs 0x50 bs)
    (entry : DequeCaller domain v caller pc) :
    Separate w (caller 11+cur.first) cur.len ∧
      Meter domain w (loopRAM w cur.len bs m) work calls := by
  have same : VisitWrites v (loopRAM w cur.len bs m) m := step.call.loopRead step.args entry
  have := step.args.sp
  have := step.call.reader
  have := step.call.machine
  have := entry.top
  have := entry.machine
  have := entry.high
  have := entry.room
  have := step.state.outside.2
  have := step.state.driver.bounds.2
  have kept := step.state.budget.keep
    (a := loopRAM w cur.len bs m) (fun k lo hi => same k (by omega) (by omega))
  refine ⟨⟨.inr (by omega), .inr (by omega), by omega⟩,
    by omega, fun k lo hi => entry.mapped k (by omega) (by omega), ?_,
    fun _ => ⟨fun k lo hi => entry.mapped k (by omega) (by omega),
      fun k lo hi => entry.mapped k (by omega) (by omega), ?_, ?_⟩⟩
  · rw [step.call.machine]; exact kept.balance
  · rw [step.call.machine]; exact kept.spent
  rw [step.call.machine]; exact kept.dispatched

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
