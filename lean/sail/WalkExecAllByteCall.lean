import WalkExecAllPairRead
import WalkExecAllByteModel
import ExecPolicyByteOperands
import WalkExecAllLiteralMemory
import WalkExecAllUnaryEntry

/-! Connect one or two selector reads to the packed walker, restoring
  its cursor at the next instruction even when the result is empty. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge VM.CPolicyBytes PolicyOp.ByteOp

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z m : RAM} {lengths storage slots pos cursor : Nat} {b l r : UInt8} {kind : Kind}
  {work : Work} {calls : UInt32} {rest : Bytes} {policy byte operand source writer cell : Nat}

def ByteReady (e : Main) (k : Scope) (pos : Nat) (rest : Bytes)
    (s : Cpu) (z : RAM) (work : Work) (calls : UInt32)
    (policy : Nat) (b : UInt8) (kind : Kind) (xs ys : Bytes) :=
  ∃ ret t m u fuel i j,
    PolicyResume e t ret b kind.code m ∧ ReadStep e.v m z ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack ∧
    PolicyOp.Active e.domain t u ret m ∧
    PolicyOp.Pair.Span e.domain t m 576 i xs ∧ PolicyOp.Pair.Span e.domain t m 560 j ys ∧
    Safe t i xs ∧ Safe t j ys ∧ u 10 = ys.length ∧
    Link.AtPC e.text e.domain s fuel (policy+259) u m

theorem BaseHandler.byteRead {site : BatchId.Site} {take reader : Nat}
    {sites : BaseSites} {fmt : UInt8} {args : Bytes}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (linked : PolicyOp.ByteOp.Linked e.text e.bytes e.addr policy sites.operand sites.source)
    (unary : kind.binary = false)
    (entered : UnaryEntry e policy k (pos+1+args.length) b kind.code l fmt rest s z
      (Batch.unitCost work) (calls+1) w)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w) :
    match SourceOp.value st.registers st.banks k.ids.head? l,
        rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r) with
    | some xs, some ys => ByteReady e k (pos+1+args.length) rest s z (Batch.unitCost work)
        (calls+1) policy b kind xs ys
    | _, _ => FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner := by
  have entry := handler.ctrl.entry
  obtain ⟨t,h,_,saved,call,writes,current,hit⟩ := entered
  obtain ⟨stack,machine,input⟩ := unaryInputs call saved entry handler.space current.budget
  have before := writes.before.trans paid.writes
  have state := current
  rw [handler.origin] at state linked
  have sp := call.top.trans saved.args.sp
  have rd := call.reader
  have target := call.machine.trans saved.call.machine
  have ordinal := (before.ordinal entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  have := input.rom
  have := machine.above
  obtain ⟨m, scratch, result⟩ := linked.run (bs := [fmt]) (r := r) (kind := kind)
    handler.move.move.entry handler.move.image hit stack call.opCode machine.room
    input.header input.above input.wire (by simpa [following,unary] using input.input)
    input.apart state.rom.toRodata (by omega)
    (x := SourceOp.value st.registers st.banks k.ids.head? l)
    (y := SourceOp.value st.registers st.banks k.ids.head? r)
    (paid.data.2.resolveSpanWith handler.ctrl handler.move handler.access handler.space handler.arena
      handler.gap handler.endPtr handler.rom before.control.range ordinal (by omega)
      (.inr (by omega)) target state (by decide))
    (paid.data.2.resolveSpanWith handler.ctrl handler.move handler.access handler.space handler.arena
      handler.gap handler.endPtr handler.rom before.control.range ordinal (by omega)
      (.inr (by omega)) target state (by decide))
  obtain ⟨spills,changed,updated⟩ := afterUnary handler saved call writes current scratch
  have code := handler.control
  have resume := localResume saved code.effect layout call spills
  have reject (failed : PolicyOp.Answer e.text e.domain s t (e.start+595) m false) :
      FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner := by
    have status := resume.resume failed (fun _ _ => rfl) (fun _ _ _ => rfl)
    exact ⟨_, changed.range,
      (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
        code.finish.status code.finish.exit code.finish.image⟩
  cases left : SourceOp.value st.registers st.banks k.ids.head? l <;>
    cases right : rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r) <;>
    rw [left, right] at result
  · exact reject result
  · exact reject result
  · exact reject result
  obtain ⟨fuel, u, i, j, active, _, first, second, safe, safe', size, next⟩ := result
  exact ⟨_, t, m, u, fuel, i, j, resume, changed, updated, active,
    first, second, safe, safe', size, next⟩

theorem Paid.aluByteRead {site : BatchId.Site} {take reader ret : Nat} {xByte yByte : UInt8}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (xByte::yByte::rest)
      st s a z work calls cursor w)
    (origin : e.addr = 0x1bca0)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entered : AluEntry e k pos b kind.code l r rest s z (Batch.unitCost work) (calls+1) policy ret)
    (linked : PolicyOp.ByteOp.Linked e.text e.bytes e.addr policy operand source)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1c008 ≤ 0x1bca0+e.bytes.length)
    (binary : kind.binary = true) :
    match SourceOp.value st.registers st.banks k.ids.head? l,
        rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r) with
    | some xs, some ys => ByteReady e k (pos+3) rest s z (Batch.unitCost work)
        (calls+1) policy b kind xs ys
    | _, _ => FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner := by
  obtain ⟨t,h,call,writes,state⟩ := entered
  obtain ⟨stack,machine,args⟩ := call.prepare ctrl.entry space state.budget
  obtain ⟨_,hit⟩ := call.hit
  have data := state
  rw [origin] at linked data
  have sp := call.top
  have rd := call.reader
  have target := call.machine
  have ordinal := (aluOrdinal (e := e) writes ctrl.entry).trans
    ((paid.writes.ordinal ctrl.entry).trans (paid.before.walk.2.ordinal paid.before.idle))
  have := args.rom
  have := machine.above
  obtain ⟨m, scratch, result⟩ := linked.run (bs := []) (r := r) (kind := kind) move.move.entry move.image hit stack call.kind machine.room
    args.header args.above args.wire (by simpa [following,binary] using args.input) args.apart data.rom.toRodata (by omega)
    (x := SourceOp.value st.registers st.banks k.ids.head? l)
    (y := SourceOp.value st.registers st.banks k.ids.head? r)
    (paid.data.2.resolveAluSpan ctrl move access space arena gap endPtr rom
      (writes.range.trans paid.writes.control.range) ordinal sp rd target data (by decide))
    (paid.data.2.resolveAluSpan ctrl move access space arena gap endPtr rom
      (writes.range.trans paid.writes.control.range) ordinal sp rd target data (by decide))
  obtain ⟨resume,changed,afterRead⟩ := call.after ctrl.entry space origin writes state scratch
  have reject (failed : PolicyOp.Answer e.text e.domain s t ret m false) :
      FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner := by
    have status := resume.resume failed (fun _ _ => rfl) (fun _ _ _ => rfl)
    exact ⟨_, changed.range,
      (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
        code.finish.status code.finish.exit code.finish.image⟩
  cases left : SourceOp.value st.registers st.banks k.ids.head? l <;>
    cases right : rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r) <;>
    rw [left, right] at result
  · exact reject result
  · exact reject result
  · exact reject result
  obtain ⟨fuel, u, i, j, active, _, first, second, safe, safe', size, next⟩ := result
  exact ⟨ret,t,m,u,fuel,i,j,resume,changed,afterRead,active,first,second,safe,safe',size,next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
