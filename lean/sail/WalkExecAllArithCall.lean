import WalkExecAllAluReady
import WalkExecAllArithModel
import WalkExecAllPairRead
import WalkExecAllLiteralMemory
import ExecPolicyArithOperands

/-! Two numeric reads start from the paid instruction. Either a
  missing source or an invalid width unwinds the policy call. The
  walker resumes with both converted words and an advanced reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w : Registers}
  {a z : RAM} {lengths storage slots pos cursor : Nat} {b kind l r : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes} {policy byte operand source writer cell : Nat}

def ArithReady (e : Main) (k : Scope) (pos : Nat) (rest : Bytes)
    (s : Cpu) (z : RAM) (work : Work) (calls : UInt32)
    (policy : Nat) (b kind : UInt8) (x y : UInt64) :=
  ∃ ret t m u fuel,
    PolicyResume e t ret b kind m ∧ ReadStep e.v m z ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack ∧
    PolicyOp.Frame e.domain t u ret m ∧
    PolicyOp.VerifyMachine e.domain t m work ∧ u 8 = t 10 ∧ u 9 = t 13 ∧ u 18 = t 12 ∧
    u 20 = x.toNat ∧ u 10 = y.toNat ∧ Link.AtPC e.text e.domain s fuel (policy+932) u m

theorem Paid.arithRead {site : BatchId.Site} {take reader ret : Nat} {xByte yByte : UInt8}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (xByte::yByte::rest)
      st s a z work calls cursor w)
    (origin : e.addr = 0x1b658)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entered : AluEntry e k pos b kind l r rest s z (Batch.unitCost work) (calls+1) policy ret)
    (linked : PolicyOp.Arith.InputCode e.text e.bytes e.addr policy byte source)
    (convert : ∀ side, PolicyOp.Number.Code (loadLinked e.text 0) policy side)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1b9ac ≤ 0x1b658+e.bytes.length)
    (simple : PolicyOp.Arith.Simple kind) :
    match number st k.ids.head? l, number st k.ids.head? r with
    | some x, some y => ArithReady e k (pos+3) rest s z (Batch.unitCost work)
        (calls+1) policy b kind x y
    | _, _ => FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner := by
  obtain ⟨t,h,call,writes,state⟩ := entered
  obtain ⟨stack,machine,args⟩ := call.prepare ctrl.entry space state.budget
  obtain ⟨_,hit⟩ := call.hit
  have data := state
  rw [origin] at linked data
  have sp := call.top
  have rd := call.reader
  have target := call.machine
  have bounds : 4 ≤ t 12 ∧ t 12 ≤ 7 := by
    rw [call.kind]
    rcases simple with rfl | rfl | rfl | rfl <;> decide
  have ordinal := (aluOrdinal (e := e) writes ctrl.entry).trans
    ((paid.writes.ordinal ctrl.entry).trans (paid.before.walk.2.ordinal paid.before.idle))
  have := args.rom
  have := machine.above
  obtain ⟨m, scratch, result⟩ := linked.run convert move.move.entry hit stack bounds.1 bounds.2 machine
    args.header args.above args.below args.wire args.input args.apart data.rom.toRodata (by omega)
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
  cases left : number st k.ids.head? l <;> cases right : number st k.ids.head? r <;>
    unfold number at left right <;> rw [left, right] at result
  · exact reject result
  · exact reject result
  · exact reject result
  obtain ⟨fuel, u, frame, budget, _, machine, dest, op, first, second, next⟩ := result
  exact ⟨ret,t,m,u,fuel,resume,changed,afterRead,frame,budget,machine,dest,op,first,second,next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
