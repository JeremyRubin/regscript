import WalkExecLiveFrames

/-! Bound the writes of a successful REPEAT. Keep the control
  stack intact until the actual push, then narrow the cursor and
  install the new ordinal without touching the definition flag. -/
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
variable {j : Nat}

def repeatPaid (w : Registers) (len : Nat) (bs : List UInt8) (m : RAM) (work : Work) (x : Prefix) :=
  receipt w (loopRAM w len bs m) (bodyCost work (VM.units x.width.toNat))

theorem ExecCall.repeatFeeWrites (call : ExecCall v w site owner) (args : TableArgs domain v w)
    (entry : DequeCaller domain v caller pc) : ReadStep v (repeatPaid w len bs m work x) m := by
  have same : VisitWrites v (loopRAM w len bs m) m := call.loopRead args entry
  intro k scratch cursor fee
  rw [repeatPaid, receipt_outside _ _ _ _ (by rw [call.machine]; omega)]
  exact same k (by omega) cursor

theorem ExecCall.repeatPush (call : ExecCall v w site owner) (args : TableArgs domain v w)
    (entry : DequeCaller domain v caller pc) (small : n < 36) (limited : j < 4) :
    ControlWrites v (loopPushRAM w len n j x ord (repeatPaid w len bs m work x)) m := by
  have same : VisitWrites v (loopRAM w len bs m) m := call.loopRead args entry
  have := call.machine
  have := call.reader
  intro k sp fields fee ordinal
  rw [loopPushRAM, narrow.outside k (by omega) (by omega),
    activateLoop.outside k (by omega) (by omega), saveLoop.outside k (by omega),
    repeatPaid, receipt_outside _ _ _ _ (by omega)]
  exact same k sp (by omega)

theorem Instruction.repeatCounters
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs 0x50 bs)
    (entry : DequeCaller domain v caller pc) (small : n < 36) (limited : j < 4) :
    Counters v (loopPushRAM w cur.len n j x ord (repeatPaid w cur.len bs m work x))
      (bodyCost work (VM.units x.width.toNat)) calls := by
  obtain ⟨abi, _⟩ := step.call.active step.args entry step.state.driver
  have sep := (step.repeatMeter entry).1
  have meter : Counters w m work calls := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [step.call.machine]
    · exact step.state.budget.spent
    · exact step.state.budget.balance
    exact step.state.budget.dispatched
  have paid := (meter.read (bs := bs) abi sep).paid (bodyCost work (VM.units x.width.toNat))
  have result := paid.push (x := x) (ord := ord) sep small limited
  exact ⟨by rw [← step.call.machine]; exact result.spent,
    by rw [← step.call.machine]; exact result.remaining,
    by rw [← step.call.machine]; exact result.calls⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
