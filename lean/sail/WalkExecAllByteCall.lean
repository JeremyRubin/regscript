import WalkExecAllPairRead
import WalkExecAllByteModel
import ExecPolicyByteOperands
import WalkExecAllLiteralMemory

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
    (s : Cpu) (w : Registers) (z : RAM) (work : Work) (calls : UInt32)
    (policy : Nat) (b : UInt8) (kind : Kind) (xs ys : Bytes) :=
  ∃ h t m u fuel i j,
    WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner ∧
    PackedCall e.domain w t (e.site+214) (e.start+538) b kind.code h ∧
    WalkSpills e.v m h ∧ ReadStep e.v m z ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack ∧
    PolicyOp.Active e.domain t u (e.start+538) m ∧
    PolicyOp.VerifyMachine e.domain t m work ∧
    PolicyOp.Pair.Span e.domain t m 560 i xs ∧ PolicyOp.Pair.Span e.domain t m 544 j ys ∧
    Safe t i xs ∧ Safe t j ys ∧ u 10 = ys.length ∧
    Link.AtPC e.text e.domain s fuel (policy+342) u m

theorem Paid.byteRead {site : BatchId.Site} {take reader : Nat}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (VM.CPolicyBytes.args kind l r ++ rest)
      st s a z work calls cursor w)
    (origin : e.addr = 0x1b078)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (dispatch : MoveCode e.text e.start byte policy)
    (linked : PolicyOp.ByteOp.Linked e.text e.bytes e.addr policy operand source)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(4080+15*e.width) < 2^64)
    (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length)
    (family : b.toNat / 16 = 11) :
    match SourceOp.value st.registers st.banks k.ids.head? l,
        rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r) with
    | some xs, some ys => ByteReady e k (pos+1+(VM.CPolicyBytes.args kind l r).length) rest s w z (Batch.unitCost work)
        (calls+1) policy b kind xs ys
    | _, _ => FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner := by
  have shape : VM.CPolicyBytes.args kind l r ++ rest = kind.code::l::following kind r rest := by
    cases kind <;> rfl
  rw [shape] at paid
  have step := paid.op
  obtain ⟨header, tail⟩ := Scope.readByte paid.before.head
  rw [origin, header] at step
  rw [origin] at linked
  obtain ⟨abi, input⟩ := step.call.active step.args ctrl.entry step.state.driver
  rw [tail] at input
  obtain ⟨h, same, data, selected⟩ := dispatch.readKind step.hit abi input family
    (by unfold poolBase; omega)
  have route : PackedPolicy.target kind.code = 564 := by
    cases kind <;> decide +kernel
  rw [route] at selected
  obtain ⟨_, t, call, hit⟩ := dispatch.transfer selected abi step.call.execute
  obtain ⟨saved, writes, state, args⟩ := step.afterKind ctrl.entry space tail abi same data
    call.toFrame call.machine call.reader
  rw [(Scope.readByte tail).1] at state
  have stack := space.stack ctrl.entry saved call
  have machine := call.verifyMachine ctrl.entry saved state.budget
  have sp := call.top.trans saved.args.sp
  have rd := call.reader.trans saved.call.reader
  have target := call.machine.trans saved.call.machine
  have ordinal := (writes.before.ordinal ctrl.entry).trans
    ((paid.writes.ordinal ctrl.entry).trans (paid.before.walk.2.ordinal paid.before.idle))
  have := args.rom
  have := machine.above
  obtain ⟨m, scratch, result⟩ := linked.run move.move.entry move.image hit stack call.kind machine
    args.header args.above args.below args.wire args.input args.apart state.rom.toRodata (by omega)
    (x := SourceOp.value st.registers st.banks k.ids.head? l)
    (y := SourceOp.value st.registers st.banks k.ids.head? r)
    (paid.data.2.resolveSpan ctrl move access space arena gap endPtr rom
      (writes.range.trans paid.writes.control.range) ordinal sp rd target state (by decide))
    (paid.data.2.resolveSpan ctrl move access space arena gap endPtr rom
      (writes.range.trans paid.writes.control.range) ordinal sp rd target state (by decide))
  have held := pairScratch sp rd scratch
  have reject (failed : PolicyOp.Answer e.text e.domain s t (e.start+538) m false) :
      FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner := by
    have status := saved.verifyStatus code.effect held.spills failed
    exact ⟨_, held.range.trans writes.range,
      (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
        code.finish.status code.finish.exit code.finish.image⟩
  cases left : SourceOp.value st.registers st.banks k.ids.head? l <;>
    cases right : rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r) <;>
    rw [left, right] at result
  · exact reject result
  · exact reject result
  · exact reject result
  obtain ⟨fuel, u, i, j, active, budget, cursor, first, second, safe, safe', size, next⟩ := result
  have changed : ReadStep e.v m z := fun i stack pos _ =>
    (held i (by omega) pos).trans (writes i (by omega) pos)
  refine ⟨h, t, m, u, fuel, i, j, saved, call, held.spills, changed, ?_,
    active, budget, first, second, safe, safe', size, next⟩
  have old := step.state
  rw [← origin] at old
  rw [← shape] at old
  apply readArgs (args := VM.CPolicyBytes.args kind l r) old ctrl.entry origin space changed
  · exact state.budget.keep (fun i lo _ => held.field ctrl.entry i lo)
  have read := cursor.pos
  rw [rd, show e.v 2+10088+16 = e.v 2+10104 by omega] at read
  rw [read]
  cases kind <;> simp [Scope.reader, VM.CPolicyBytes.args, Kind.binary, following] <;> omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
