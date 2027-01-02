import WalkExecUnaryCall
import ExecPolicySizeRun

/-! Resolve SIZE using the local reader. The saved program position
already accounts for an escaped selector when present. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z h m : RAM} {lengths storage slots pos cursor : Nat} {b tag sel op fmt : UInt8}
  {work : Work} {calls : UInt32} {args tail rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy take reader writer cell : Nat} {effects : ReleaseControl.Effects State}
  {defs : List Routine}


theorem BaseHandler.sizeCall {word : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (unary : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (linked : PolicyOp.Size.Linked e.text e.bytes e.addr policy sites.operand sites.source word)
    (length : readLE e.initial 8 (e.v 10+80) = e.program.length)
    (entered : UnaryEntry e policy k (pos+1+args.length) b 11 sel fmt rest s z
      (Batch.unitCost work) (calls+1) w)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w) :
    match (if sel = 15 then some e.program.length else (SourceOp.value st.registers st.banks k.ids.head? sel).map List.length) with
    | none => e.result none s
    | some n =>
      ∃ m h t, ReadStep e.v m z ∧
        ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
          (Batch.unitCost work) (calls+1)
          (k.reader e.activation e.dir (pos+1+args.length) rest) e.activation.stack ∧
        WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner ∧
        Unary.Call e.domain w t (e.site+216) e.start b 11 sel fmt h ∧ WalkSpills e.v m h ∧
        PolicyOp.Size.AtWord e.text e.domain s t (e.start+595) word m n := by
  have entry := handler.ctrl.entry
  obtain ⟨t,h,_,saved,call,writes,current,hit⟩ := entered
  obtain ⟨stack,machine,input⟩ := unaryInputs call saved entry handler.space current.budget
  have := stack.top
  have := input.rom
  have := machine.above
  have size : readLE h 8 (t 10+80) = e.program.length := by
    have := entry.top
    have := entry.high
    have := entry.machine
    rw [call.machine, saved.call.machine]
    refine (read_same _ _ ?_).trans length
    intro i lo hi
    exact ((writes.before.trans paid.writes).control.range i (by omega) (by omega)
      (by omega) (by omega)).trans (paid.before.metadata.pointer i (.inr (.inr ⟨by omega, hi⟩)))
  obtain ⟨m,span,result⟩ := linked.run (value := SourceOp.value st.registers st.banks k.ids.head? sel)
    handler.move.move.entry handler.move.image hit stack call.opCode machine size input.header
    input.above input.below input.wire input.input input.apart current.rom.toRodata
    (by rw [handler.origin]; omega) (by
      exact fun ptr out arg next => handler.localRead paid saved call writes current stack
        ptr out arg next)
  have changed : PolicyOp.Pair.Scratch t m h := fun i area pos =>
    (span i (by omega)).trans (PolicyOp.verifyRAM.keep stack area pos)
  obtain ⟨spills,step,updated⟩ := afterUnary handler saved call writes current changed
  have read : ReadStep e.v m a := fun i area pos fee =>
    (step i area pos fee).trans (paid.writes i (by omega) pos fee)
  cases found : (if sel = 15 then some e.program.length else (SourceOp.value st.registers st.banks k.ids.head? sel).map List.length) <;> rw [found] at result
  · have ctrl := handler.control
    have status := localPolicyStatus saved ctrl.effect unary spills result
    exact paid.before.reject ⟨_, read.range,
      (status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
        ctrl.finish.status ctrl.finish.exit ctrl.finish.image⟩
  exact ⟨m,h,t,step,updated,saved,call,spills,result⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
