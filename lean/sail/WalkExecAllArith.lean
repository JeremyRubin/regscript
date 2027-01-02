import WalkExecAllAluModel
import WalkExecAllPolicyWrite
import WalkExecAllArithCall
import ExecPolicyArithResult

/-! Single-result arithmetic reaches the same stack writer as
  byte operations. The header pays for the full operation. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge PolicyOp.Arith

variable {e : Main} {k : Scope} {lengths storage slots pos : Nat}
  {b kind l r : UInt8} {rest : Bytes} {policy byte operand source writer cell : Nat}
  {take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Paid.aluArith {ret cursor : Nat} {xByte yByte : UInt8}
    {st : State} {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {w : Registers}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (xByte::yByte::rest)
      st s a z work calls cursor w)
    (ctrl : Control e (Cells e lengths storage))
    (origin : e.addr = 0x1b658)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entered : AluEntry e k pos b kind l r rest s z (Batch.unitCost work) (calls+1) policy ret)
    (linked : InputCode e.text e.bytes e.addr policy byte source)
    (convert : ∀ side, PolicyOp.Number.Code (loadLinked e.text 0) policy side)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1b9ac ≤ 0x1b658+e.bytes.length)
    (finish : ResultCode (loadLinked e.text 0) policy)
    (model : ArithEffects effects)
    (write : ValueWriter e lengths storage effects defs writer)
    (simple : Simple kind) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos (policyHeader b) [kind,l,r] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+3) rest) := by
  have run := Paid.arithRead (kind := kind) (l := l) (r := r) (rest := rest) paid
    origin code entered linked convert ctrl move access space arena gap endPtr rom simple
  rw [model _ _ _ _ _ _ (dispatchState st) (policyHeader_fields b).1 simple paid.data.2.clean]
  simp only [pricedWrite_header]
  change Run _ _ ((number st k.ids.head? l).bind fun x =>
    (number st k.ids.head? r).bind fun y =>
      pricedWrite (dispatchState st) b (result kind x y) 0) _
  have reject (failed : FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner) :=
    paid.before.reject (failed.prepend paid.writes.control.range)
  cases left : number st k.ids.head? l <;> cases right : number st k.ids.head? r <;>
    rw [left, right] at run
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  rename_i x y
  obtain ⟨ret, t, m, u, fuel, call, read, state, frame, budget, machine,
    dst, op, first, second, hit⟩ := run
  obtain ⟨_, _, _, arg, regs, same, entered⟩ := finish.run move.move.handler move.image
    hit frame machine dst op first second call.kind simple
  have fits : (result kind x y).length ≤ 520 := by rw [result.length]; decide
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  rw [Option.bind_some, Option.bind_some, pricedWrite, if_pos fits, if_pos (Nat.zero_le _)]
  refine paid.policyWrite (args := [xByte,yByte]) (rest := rest) (cost := 0)
    origin ctrl.entry space move write call read (by rw [free]; exact state)
    fits (Nat.zero_le _) ⟨_, _, _, arg, regs, ?_, entered⟩
  exact fun i away => same i (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
