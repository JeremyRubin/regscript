import WalkExecAllAluReady
import WalkExecAllPairRead
import WalkExecAllPairModel
import WalkExecAllLiteralMemory

/-! Link the two calls to the paid instruction. Rejection unwinds the
  same caller frames on either missing operand. Success supplies both
  spans and the reader positioned at the following instruction. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z m : RAM} {lengths storage slots pos cursor : Nat} {b kind l r : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes} {policy byte operand source writer cell : Nat}

def PairReady (e : Main) (k : Scope) (pos : Nat) (rest : Bytes)
    (s : Cpu) (z : RAM) (work : Work) (calls : UInt32)
    (policy : Nat) (b kind : UInt8) (xs ys : Bytes) :=
  ∃ ret t m u fuel i j,
    PolicyResume e t ret b kind m ∧ ReadStep e.v m z ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack ∧
    PolicyOp.Active e.domain t u ret m ∧
    PolicyOp.VerifyMachine e.domain t m work ∧
    PolicyOp.Pair.Span e.domain t m 16 i xs ∧ PolicyOp.Pair.Span e.domain t m 576 j ys ∧
    Link.AtPC e.text e.domain s fuel (policy+PolicyOp.Pair.block kind.toNat+12) u m

theorem Paid.pairRead {site : BatchId.Site} {take reader ret : Nat} {xByte yByte : UInt8}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (xByte::yByte::rest)
      st s a z work calls cursor w)
    (origin : e.addr = 0x1bca0)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entered : AluEntry e k pos b kind l r rest s z (Batch.unitCost work) (calls+1) policy ret)
    (linked : PolicyOp.Pair.Linked e.text e.bytes e.addr policy operand source)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1c008 ≤ 0x1bca0+e.bytes.length)
    (pair : PairPredicate kind) :
    match SourceOp.value st.registers st.banks k.ids.head? l,
        SourceOp.value st.registers st.banks k.ids.head? r with
    | some xs, some ys => PairReady e k (pos+3) rest s z (Batch.unitCost work)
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
  have op : t 12 = 2 ∨ t 12 = 8 ∨ t 12 = 9 := by
    rw [call.kind]
    rcases pair with rfl | rfl | rfl <;> decide
  have ordinal := (aluOrdinal (e := e) writes ctrl.entry).trans
    ((paid.writes.ordinal ctrl.entry).trans (paid.before.walk.2.ordinal paid.before.idle))
  have := args.rom
  have := machine.above
  obtain ⟨m, scratch, result⟩ := linked.run move.move.entry move.image hit stack op machine
    args.header args.above args.below args.wire args.input args.apart data.rom.toRodata (by omega)
    (paid.data.2.resolveAluPair ctrl move access space arena gap endPtr rom
      (writes.range.trans paid.writes.control.range) ordinal sp rd target data)
  obtain ⟨resume,changed,afterRead⟩ := call.after ctrl.entry space origin writes state scratch
  have reject (failed : PolicyOp.Answer e.text e.domain s t ret m false) :
      FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner := by
    have status := resume.resume failed (fun _ _ => rfl) (fun _ _ _ => rfl)
    exact ⟨_, changed.range,
      (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
        code.finish.status code.finish.exit code.finish.image⟩
  cases left : SourceOp.value st.registers st.banks k.ids.head? l <;>
    cases right : SourceOp.value st.registers st.banks k.ids.head? r <;>
    rw [left, right] at result
  · exact reject result
  · exact reject result
  · exact reject result
  obtain ⟨fuel, u, i, j, active, budget, _, first, second, next⟩ := result
  rw [call.kind] at next
  exact ⟨ret,t,m,u,fuel,i,j,resume,changed,afterRead,active,budget,first,second,next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
