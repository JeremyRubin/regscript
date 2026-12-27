import WalkExecRepeatArgs
import WalkExecEmptyResult

/-! Run the REPEAT operand reads and body debit after dispatch.
  Map each rejection to the enclosing deque cleanup, including
  nesting overflow before either operand is read. -/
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

theorem Instruction.status {b : UInt8} {status : Nat}
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (same : ∀ k, v 2+22472 ≤ k → k < v 2+22576 → a k = m k)
    (back : ∃ cost t, Preserved w t ∧ t 10 = status ∧ Link.AtPC text domain s cost (site+214) t a) :
    AtStatus text domain s v caller pc a site owner status := by
  obtain ⟨_, t, saved, value, hit⟩ := back
  have held : Restores w t := fun i _ free => saved i free
  exact ⟨_, t, hit, step.args.restored held hit,
    (step.frame.steady (.ofRestores held)).keepAboveReturns same,
    step.call.toExecRegs.after held, value⟩

theorem Instruction.invalid {b : UInt8}
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (finish : ExecFinish text site start) (same : VisitWrites v a m)
    (back : Invalid text domain s w (site+214) a) :
    ThroughFree text domain s v caller pc a site owner false := by
  have status := step.status (status := 0) (a := a)
    (fun k lo _ => same k (by omega) (by omega)) back
  exact (status.failed finish.status finish.image (by decide) (by decide)).free
    finish.status finish.exit finish.image

theorem Instruction.repeatRead
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs 0x50 bs)
    (code : LoopStep text start reader) (finish : ExecFinish text site start)
    (entry : DequeCaller domain v caller pc) (shared : SharedDepth v m cur live)
    (head : cur.rest program = bs) :
    let a := loopRAM w cur.len bs m
    if 4 ≤ live.loops then ThroughFree text domain s v caller pc m site owner false
    else match readLoop bs with
      | none => ThroughFree text domain s v caller pc a site owner false
      | some x =>
        if x.width.toNat = 0 ∨ work.remaining.toNat < VM.units x.width.toNat then
          ThroughFree text domain s v caller pc a site owner false
        else Admitted text domain s start (site+214) (caller 11+cur.first) cur.len w x
          (receipt w a (bodyCost work (VM.units x.width.toNat))) := by
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [head] at input
  have countEq : readLE m 4 (w 12+464) = live.loops := by
    rw [step.call.reader]; exact shared.loops
  have parse := code.read step.hit abi (step.call.loopStack step.args entry).1 countEq input
  dsimp only
  split
  · rename_i full
    rw [if_pos full] at parse
    exact step.invalid finish (fun _ _ _ => rfl) parse
  rename_i room
  rw [if_neg room] at parse
  have same : VisitWrites v (loopRAM w cur.len bs m) m := step.call.loopRead step.args entry
  unfold ParsedLoop at parse
  cases read : readLoop bs with
  | none =>
    rw [read] at parse
    exact step.invalid finish same parse
  | some x =>
    rw [read] at parse
    obtain ⟨_, _, body, hit⟩ := parse
    obtain ⟨apart, meter⟩ := step.repeatMeter entry
    have result := code.fee.execute code.toLoopEntry hit body step.call.execute (abi.fits 10)
      (fun _ => meter) apart .word64
    rw [charge] at result
    dsimp only
    split
    · rename_i reject
      rw [if_pos reject] at result
      exact step.invalid finish same result.2
    rename_i paid
    rw [if_neg paid] at result
    exact result

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
