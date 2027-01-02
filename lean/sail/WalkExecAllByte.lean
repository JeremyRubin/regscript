import WalkExecAllAluModel
import WalkExecAllByteWrite

/-! Resolve byte operations for both register and bank destinations.
  Unary instructions never consult a second selector. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge VM.CPolicyBytes PolicyOp.ByteOp

variable {e : Main} {k : Scope} {lengths storage slots pos : Nat}
  {b l r : UInt8} {kind : Kind} {rest : Bytes} {policy byte operand source writer cell : Nat}
  {take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BaseHandler.packedBytes {sites : BaseSites} {fmt : UInt8} {args : Bytes}
    {st : State} {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {w : Registers} {cursor : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (linked : PolicyOp.ByteOp.Linked e.text e.bytes e.addr policy sites.operand sites.source)
    (loops : RunCode (loadLinked e.text 0) policy)
    (out : WriterCode (loadLinked e.text 0) policy)
    (model : ByteEffects effects)
    (write : ValueWriter e lengths storage effects defs writer)
    (unary : kind.binary = false)
    (entered : UnaryEntry e policy k (pos+1+args.length) b kind.code l fmt rest s z
      (Batch.unitCost work) (calls+1) w)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos (policyHeader b) [kind.code,l] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have run := handler.byteRead (kind := kind) (r := 0) layout linked unary entered paid
  have bound := paid.data.2.sourceBound handler.arena k.ids.head?
  rw [show [kind.code,l] = VM.CPolicyBytes.args kind l 0 by simp [VM.CPolicyBytes.args, unary]]
  rw [model _ _ _ _ _ _ (dispatchState st) (policyHeader_fields b).1 paid.data.2.clean bound]
  simp only [writeValue_header]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? l).bind fun xs =>
    (rightValue kind (SourceOp.value st.registers st.banks k.ids.head? 0)).bind fun ys =>
      writeValue (dispatchState st) b (kind.output xs ys)) _
  have reject (failed : FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner) :=
    paid.before.reject (failed.prepend paid.writes.control.range)
  cases left : SourceOp.value st.registers st.banks k.ids.head? l <;>
    cases right : rightValue kind (SourceOp.value st.registers st.banks k.ids.head? 0) <;>
    rw [left, right] at run
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  refine Paid.byteWrite (kind := kind) (args := args) (rest := rest) paid handler.origin
    handler.control handler.ctrl.entry handler.space handler.move loops out write (bound _ _ left) ?_ ?_ run
  · simp [rightValue, unary] at right
    cases right
    decide
  intro _
  simpa [rightValue, unary] using right.symm

theorem Paid.aluBytes {ret cursor : Nat} {xByte yByte : UInt8}
    {st : State} {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {w : Registers}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (xByte::yByte::rest)
      st s a z work calls cursor w)
    (ctrl : Control e (Cells e lengths storage))
    (origin : e.addr = 0x1bca0)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entered : AluEntry e k pos b kind.code l r rest s z (Batch.unitCost work) (calls+1) policy ret)
    (linked : PolicyOp.ByteOp.Linked e.text e.bytes e.addr policy operand source)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1c008 ≤ 0x1bca0+e.bytes.length)
    (loops : RunCode (loadLinked e.text 0) policy)
    (out : WriterCode (loadLinked e.text 0) policy)
    (model : ByteEffects effects)
    (write : ValueWriter e lengths storage effects defs writer)
    (binary : kind.binary = true) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos (policyHeader b) [kind.code,l,r] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+3) rest) := by
  have run := Paid.aluByteRead (kind := kind) (l := l) (r := r) (rest := rest) paid
    origin code entered linked ctrl move access space arena gap endPtr rom binary
  have bound := paid.data.2.sourceBound arena k.ids.head?
  rw [show [kind.code,l,r] = VM.CPolicyBytes.args kind l r by simp [VM.CPolicyBytes.args, binary]]
  rw [model _ _ _ _ _ _ (dispatchState st) (policyHeader_fields b).1 paid.data.2.clean bound]
  simp only [writeValue_header]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? l).bind fun xs =>
    (rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r)).bind fun ys =>
      writeValue (dispatchState st) b (kind.output xs ys)) _
  have reject (failed : FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner) :=
    paid.before.reject (failed.prepend paid.writes.control.range)
  cases left : SourceOp.value st.registers st.banks k.ids.head? l <;>
    cases right : rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r) <;>
    rw [left, right] at run
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  refine Paid.byteWrite (kind := kind) (args := [xByte,yByte]) (rest := rest) paid origin code
    ctrl.entry space move loops out write (bound _ _ left) ?_ ?_ run
  · simp only [rightValue, binary, ↓reduceIte] at right
    exact bound _ _ right
  intro unary
  simp [unary] at binary

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
