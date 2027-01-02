import WalkExecAllArith
import WalkExecAllPair
import WalkExecAllByte

/-! Run the selected operation after the grouped reader. Reserved
  selector pairs reject the instruction. Every valid pair consumes
  exactly two bytes of program, regardless of the operation. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {lengths storage slots pos : Nat}
  {b x y : UInt8} {rest : Bytes} {policy byte operand source writer cell ret : Nat}
  {putBool take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Control.packedAlu (ctrl : Control e (Cells e lengths storage))
    (origin : e.addr = 0x1b658)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (decode : AluReader e lengths storage policy ret)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1b9ac ≤ 0x1b658+e.bytes.length)
    (numbers : PolicyOp.Arith.InputCode e.text e.bytes e.addr policy byte source)
    (convert : ∀ side, PolicyOp.Number.Code (loadLinked e.text 0) policy side)
    (result : PolicyOp.Arith.ResultCode (loadLinked e.text 0) policy)
    (pred : PolicyOp.Pair.Linked e.text e.bytes e.addr policy operand source)
    (equal : PolicyOp.Pair.EqualCode (loadLinked e.text 0) policy)
    (finish : PolicyOp.Pair.EqualFinish (loadLinked e.text 0) policy)
    (logic : PolicyOp.Pair.BoolCode (loadLinked e.text 0) policy)
    (scan : PolicyOp.Pair.ShortCircuit (loadLinked e.text 0) policy)
    (unary : PolicyOp.Unary.Code (loadLinked e.text 0) policy putBool)
    (put : PolicyOp.PutBool.Code (loadLinked e.text 0) putBool writer)
    (bytes : PolicyOp.ByteOp.Linked e.text e.bytes e.addr policy operand source)
    (loops : PolicyOp.ByteOp.RunCode (loadLinked e.text 0) policy)
    (out : PolicyOp.ByteOp.WriterCode (loadLinked e.text 0) policy)
    (alu : AluEffects effects) (arith : ArithEffects effects)
    (pair : PairEffects effects) (byteOps : ByteEffects effects)
    (write : ValueWriter e lengths storage effects defs writer)
    (family : b.toNat / 16 = 8) (slot : Extensions.Alu.slot x y < 996) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [x,y] rest := by
  intro st s a z work calls cursor w paid
  have entered := decode (x := x) (y := y) (rest := rest) paid family slot
  rw [alu _ _ _ _ _ _ family]
  unfold AluRead at entered
  cases h : Extensions.Alu.decode x y with
  | none =>
    rw [h] at entered
    exact Link.ThroughMemory.done (paid.before.reject (entered.prepend paid.writes.control.range))
  | some args =>
    obtain ⟨kind,l,r,rfl,which⟩ := aluCases h
    rw [h] at entered
    change AluEntry e k pos b kind l r rest s z (Batch.unitCost work) (calls+1) policy ret at entered
    rcases which with simple | predicate | ⟨op,binary,rfl⟩
    · exact paid.aluArith ctrl origin code entered numbers convert move access space arena gap
        endPtr rom result arith write simple
    · exact paid.aluPair ctrl origin code entered pred move access space arena gap endPtr rom
        equal finish logic scan unary put pair write predicate
    exact paid.aluBytes (kind := op) ctrl origin code entered bytes move access space arena gap
      endPtr rom loops out byteOps write binary

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
