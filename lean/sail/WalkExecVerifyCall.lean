import WalkExecVerifySource
import WalkExecControlCode

/-! Call the linked VERIFY policy from a funded packed dispatch.
  The post-header budget is the input to the span charge. -/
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

theorem verifyHandled : Effect.handles 0x52 := by unfold Effect.handles; decide

structure VerifyBlocks (text bytes : List Nat) (addr policy : Nat) : Prop where
  address : addr = 0x19188
  constants : SourceOp.Data bytes
  handler : ∃ operand source, PolicyOp.VerifyHandler text bytes addr policy operand source ∧
    SourceOp.Code (loadLinked text 0) source ∧ SourceOp.AccessCode (loadLinked text 0) source

theorem EffectCall.verifyMachine {kind : UInt8} (call : EffectCall v t start kind)
    (entry : DequeCaller domain v caller pc)
    (data : ExecBudget v m work calls) :
    PolicyOp.VerifyMachine domain t m work := by
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  have := call.machine
  have := call.sp
  have := entry.low
  refine ⟨by omega, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by rw [call.machine]; exact data.spent, by rw [call.machine]; exact data.balance⟩
  rw [call.machine, data.pool]
  unfold poolBase
  omega

theorem Instruction.verifyCall
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs 0x52 (sel::bs))
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : VerifyBlocks text bytes addr policy)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (head : cur.rest program = sel::bs)
    (reads : OperandReads text domain v m file banks) :
    ∃ t, WalkCaller domain v w t caller pc m site owner ∧ EffectCall v t start 19 ∧
      PolicyOp.VerifyResult text domain s t (start+430)
        (PolicyOp.verifyRAM t cur.len (sel::bs) m) work
        (SourceOp.value file banks (currentOrdinal v m) sel) := by
  have eq := linked.address
  subst addr
  obtain ⟨operand, source, policyCode, common, access⟩ := linked.handler
  obtain ⟨t, _, frame, call, hit⟩ :=
    step.policyCall (kind := 19) code.layout code.effect verifyHandled rfl
  have stack := call.stack entry space
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  have rd : t 11 = w 12 := call.reader.trans step.call.reader.symm
  rw [head, ← rd] at input
  have data := call.verifyMachine entry step.state.budget
  have := stack.top
  have := call.sp
  have := call.reader
  have := call.machine
  have := entry.top
  have := entry.high
  have := entry.machine
  have := step.state.driver.bounds.2
  have := space.wire
  have := space.rom
  refine ⟨t, frame, call, policyCode.run code.reserve.entry code.layout.image hit stack call.op
    data (by rw [rd]; exact abi.header) (by omega) (by omega) abi.program input
    (by omega) step.state.rom.toRodata (by omega) ?_⟩
  intro u n invoked next
  have writes : PolicyRead v (PolicyOp.verifyRAM t cur.len (sel::bs) m) m :=
    fun i scratch pos => PolicyOp.verifyRAM.keep stack (by omega) (by omega)
  have machine := invoked.machine.trans call.machine
  have scratch : v 2-736 ≤ u 12 ∧ u 12+16 ≤ v 2 := by rw [invoked.out]; omega
  exact reads writes.range machine (by omega) common access code.layout.image next invoked.args
    (step.state.operandInputs entry linked.constants space.rom writes machine scratch)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
