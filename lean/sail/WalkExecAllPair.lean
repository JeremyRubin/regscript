import WalkExecAllAluModel
import WalkExecAllPairWrite

/-! Close the three paired handlers for every destination. Either
  selector can be unavailable, even when the instruction is funded. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {lengths storage slots pos : Nat}
  {b kind l r : UInt8} {rest : Bytes} {policy byte operand source writer cell : Nat}
  {putBool take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Paid.aluPair {ret cursor : Nat} {xByte yByte : UInt8}
    {st : State} {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {w : Registers}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (xByte::yByte::rest)
      st s a z work calls cursor w)
    (ctrl : Control e (Cells e lengths storage))
    (origin : e.addr = 0x1bca0)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entered : AluEntry e k pos b kind l r rest s z (Batch.unitCost work) (calls+1) policy ret)
    (linked : PolicyOp.Pair.Linked e.text e.bytes e.addr policy operand source)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1c008 ≤ 0x1bca0+e.bytes.length)
    (equal : PolicyOp.Pair.EqualCode (loadLinked e.text 0) policy)
    (finish : PolicyOp.Pair.EqualFinish (loadLinked e.text 0) policy)
    (logic : PolicyOp.Pair.BoolCode (loadLinked e.text 0) policy)
    (scan : PolicyOp.Pair.ShortCircuit (loadLinked e.text 0) policy)
    (unary : PolicyOp.Unary.Code (loadLinked e.text 0) policy putBool)
    (put : PolicyOp.PutBool.Code (loadLinked e.text 0) putBool writer)
    (model : PairEffects effects)
    (write : ValueWriter e lengths storage effects defs writer)
    (pair : PairPredicate kind) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos (policyHeader b) [kind,l,r] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+3) rest) := by
  have run := Paid.pairRead (kind := kind) (l := l) (r := r) (rest := rest) paid
    origin code entered linked ctrl move access space arena gap endPtr rom pair
  rw [model _ _ _ _ _ _ (dispatchState st) (policyHeader_fields b).1 pair paid.data.2.clean]
  simp only [pricedWrite_header]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? l).bind fun xs =>
    (SourceOp.value st.registers st.banks k.ids.head? r).bind fun ys =>
      pricedWrite (dispatchState st) b (pairValue kind xs ys) (pairCost kind xs ys)) _
  have reject (failed : FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner) :=
    paid.before.reject (failed.prepend paid.writes.control.range)
  cases left : SourceOp.value st.registers st.banks k.ids.head? l <;>
    cases right : SourceOp.value st.registers st.banks k.ids.head? r <;>
    rw [left, right] at run
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  exact Paid.pairWrite (kind := kind) (rest := rest) paid origin code
    ctrl.entry space equal finish logic scan unary put write pair
    (paid.data.2.sourceBound arena _ _ _ left) (paid.data.2.sourceBound arena _ _ _ right) run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
