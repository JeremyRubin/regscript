import WalkExecAllUnaryEntry
import ExecPolicyUnaryRun

/-! Resolve NOT using the local reader. The saved program position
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

theorem BaseHandler.localRead {u : Registers} {pc n : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (call : Unary.Call e.domain w t (e.site+216) e.start b op sel fmt h)
    (writes : VisitWrites e.v h z)
    (current : ExecutionState e.domain e.v h (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes (Batch.unitCost work) (calls+1)
      (k.reader e.activation e.dir (pos+1+args.length) rest) e.activation.stack)
    (stack : PolicyOp.Stack e.domain t (e.start+595))
    (machine : u 10 = t 10) (out : u 12 = PolicyOp.base t+16)
    (invoked : SourceOp.Args u pc sel)
    (hit : Link.AtPC e.text e.domain s n sites.source u (PolicyOp.verifyRAM t 2 [sel,fmt] h)) :
    SourceOp.Reads e.text e.domain s u pc (PolicyOp.verifyRAM t 2 [sel,fmt] h)
      (SourceOp.value st.registers st.banks k.ids.head? sel) := by
  have entry := handler.ctrl.entry
  have clear : 0x1bca0+e.bytes.length ≤ e.v 2-writerDepth ∨ e.v 2+22576 ≤ 0x1bca0 := by
    rcases handler.space.rom with lo | hi
    · exact .inl (Nat.le_trans lo (Nat.sub_le_sub_left (by decide) _))
    exact .inr hi.1
  have before := writes.before.trans paid.writes
  have ordinal := (before.ordinal entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  have target := machine.trans (call.machine.trans saved.call.machine)
  have := call.top.trans saved.args.sp
  have := call.reader
  have := stack.top
  have scratch : e.v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ e.v 2 := by rw [out]; omega
  have held (i : Nat) (area : i < e.v 2-writerDepth ∨ e.v 2 ≤ i)
      (_ : i < e.v 2+10104 ∨ e.v 2+10112 ≤ i) : PolicyOp.verifyRAM t 2 [sel,fmt] h i = h i :=
    PolicyOp.verifyRAM.keep stack (by omega) (by omega)
  have range : RangeWrites e.v (PolicyOp.verifyRAM t 2 [sel,fmt] h) h :=
    fun i area cur _ _ => held i area (by omega)
  rw [handler.origin] at current
  have input := current.operandInputsWithin (depth := writerDepth) entry handler.move.constants clear held target scratch
  rw [ordinal] at input
  exact handler.ctrl.reads paid.data.2 (range.trans before.control.range) target scratch
    handler.move.select handler.access handler.move.image hit invoked input

theorem BaseHandler.unaryCall {putBool : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (unary : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (linked : PolicyOp.Unary.Linked e.text e.bytes e.addr policy sites.operand sites.source putBool)
    (entered : UnaryEntry e policy k (pos+1+args.length) b 10 sel fmt rest s z
      (Batch.unitCost work) (calls+1) w)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w) :
    match SourceOp.value st.registers st.banks k.ids.head? sel with
    | none => e.result none s
    | some xs =>
      ∃ m h t, ReadStep e.v m z ∧
        ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
          (Batch.unitCost work) (calls+1)
          (k.reader e.activation e.dir (pos+1+args.length) rest) e.activation.stack ∧
        WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner ∧
        Unary.Call e.domain w t (e.site+216) e.start b 10 sel fmt h ∧ WalkSpills e.v m h ∧
        PolicyOp.Unary.AtPut e.text e.domain s t (e.start+595) policy putBool m
          (!ReleaseWords.truth xs) := by
  have entry := handler.ctrl.entry
  obtain ⟨t,h,_,saved,call,writes,current,hit⟩ := entered
  obtain ⟨stack,machine,input⟩ := unaryInputs call saved entry handler.space current.budget
  have := stack.top
  have := input.rom
  have := machine.above
  obtain ⟨m,span,result⟩ := linked.run (value := SourceOp.value st.registers st.banks k.ids.head? sel)
    handler.move.move.entry handler.move.image hit stack call.opCode machine input.header
    input.above input.below input.wire input.input input.apart current.rom.toRodata
    (by rw [handler.origin]; omega) (by
      exact fun invoked next => handler.localRead paid saved call writes current stack
        invoked.machine invoked.out invoked.args next)
  have changed : PolicyOp.Pair.Scratch t m h := fun i area pos =>
    (span i (by omega)).trans (PolicyOp.verifyRAM.keep stack area pos)
  obtain ⟨spills,step,updated⟩ := afterUnary handler saved call writes current changed
  have read : ReadStep e.v m a := fun i area pos fee =>
    (step i area pos fee).trans (paid.writes i (by omega) pos fee)
  cases found : SourceOp.value st.registers st.banks k.ids.head? sel <;> rw [found] at result
  · have ctrl := handler.control
    have status := localPolicyStatus saved ctrl.effect unary spills result
    exact paid.before.reject ⟨_, read.range,
      (status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
        ctrl.finish.status ctrl.finish.exit ctrl.finish.image⟩
  exact ⟨m,h,t,step,updated,saved,call,spills,result⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
