import WalkExecVerifyCall
import WalkExecArgFields

/-! Recover the active reader and the charged driver state after
  VERIFY. Both word stores stay outside the saved walk frames. -/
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
variable {policy take workspace slots width lengths storage : Nat}
  {st : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {invoke : ReleaseControl.Invoke ReleaseMachine.State} {dir : ReleaseControl.Directory}
  {definition : Option Nat}
open ReleaseBatch
variable {t u r : Registers} {fuel operand : Nat}
  {banks : List ReleaseMachine.Bank} {file : Register → Bytes}

theorem EffectCall.verifyRead (call : EffectCall v t start 19)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs)
    (head : cur.rest program = sel::bs)
    (same : ∀ i, (i < PolicyOp.base t+16 ∨ PolicyOp.base t+32 ≤ i) →
      a i = PolicyOp.verifyRAM t cur.len (sel::bs) m i) :
    PolicyRead v a m ∧ ExecutionState domain v a (caller 11) program count addr bytes work calls
      (cur.afterId program) fs := by
  have stack := call.stack entry space
  have := stack.top
  have := call.sp
  have := call.reader
  have writes : PolicyRead v a m := fun i scratch pos =>
    (same i (by omega)).trans (PolicyOp.verifyRAM.keep stack (by omega) (by omega))
  refine ⟨writes, writes.executed entry space state ?_⟩
  have length := state.driver.unread
  rw [head] at length
  have := state.driver.bounds.1
  have := state.driver.bounds.2
  have := state.driver.data.bytes.small
  rw [read_same _ _ (fun i lo hi => same i (by omega)), PolicyOp.verifyRAM,
    OperandReader.advance, call.reader]
  have pos : cur.len-(sel::bs).length+1 = (cur.afterId program).pos := by
    simp only [Suspended.afterId, head, List.length_cons] at *
    omega
  rw [← pos]
  exact read_store _ _ _ _ (by simp only [List.length_cons] at *; omega)

theorem EffectCall.verifyMeter {next : Work}
    (call : EffectCall v t start 19)
    (entry : DequeCaller domain v caller pc)
    (writes : PolicyRead v a m)
    (state : ExecutionState domain v a (caller 11) program count addr bytes work calls cur fs) :
    let z := receipt t a next
    ReadStep v z m ∧ WalkSpills v z m ∧
      ExecutionState domain v z (caller 11) program count addr bytes next calls cur fs := by
  let z := receipt t a next
  have same : MeterWrites v z a := by
    intro k apart
    unfold z receipt
    rw [call.machine, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  have := call.sp
  have visit : Writer v t :=
    ⟨⟨by omega, call.machine, call.reader, call.dst⟩, call.fits, by omega⟩
  have := state.rom.outside.2
  exact ⟨fun i sp pos fee => (same i fee).trans (writes i (by omega) pos),
    fun i h => (same.stack entry i (by omega)).trans (writes.spills i h),
    same.driver entry state.driver state.outside, state.budget.receipt visit next,
    state.rom.keep (fun i lo hi => same i (by omega)), state.outside⟩

theorem WalkCaller.verifyStatus {ok : Bool}
    (frame : WalkCaller domain v w t caller pc m site owner)
    (code : EffectCode text bytes addr start policy) (saved : WalkSpills v a m)
    (answer : PolicyOp.Answer text domain s t (start+538) a ok) :
    AtStatus text domain s v caller pc a site owner (stepStatus ok.toNat) := by
  obtain ⟨_, u, kept, result, hit⟩ := answer
  rw [← result]
  exact (frame.keep saved).effectReturn code kept hit

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
