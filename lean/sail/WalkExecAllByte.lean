import WalkExecAllByteWrite

/-! Resolve the five byte handlers for both register and bank
  destinations. Unary instructions never consult a second selector. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge VM.CPolicyBytes PolicyOp.ByteOp

variable {e : Main} {k : Scope} {lengths storage slots pos : Nat}
  {b l r : UInt8} {kind : Kind} {rest : Bytes} {policy byte operand source writer cell : Nat}
  {take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Control.packedBytes (ctrl : Control e (Cells e lengths storage))
    (origin : e.addr = 0x19188)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (dispatch : MoveCode e.text e.start byte policy)
    (linked : PolicyOp.ByteOp.Linked e.text e.bytes e.addr policy operand source)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x194dc ≤ 0x19188+e.bytes.length)
    (loops : RunCode (loadLinked e.text 0) policy)
    (out : WriterCode (loadLinked e.text 0) policy)
    (model : ByteEffects effects)
    (write : ValueWriter e lengths storage effects defs writer)
    (family : b.toNat / 16 = 11) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b (VM.CPolicyBytes.args kind l r) rest := by
  intro st s a z work calls cursor w paid
  have run := Paid.byteRead (kind := kind) (l := l) (r := r) (rest := rest) paid
    origin code dispatch linked ctrl move access space arena gap endPtr rom family
  have bound := paid.data.2.sourceBound arena k.ids.head?
  rw [model _ _ _ _ _ _ (dispatchState st) family paid.data.2.clean bound]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? l).bind fun xs =>
    (rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r)).bind fun ys =>
      pricedWrite (dispatchState st) b (kind.output xs ys) (VM.units (xs.length+ys.length))) _
  have reject (failed : FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner) :=
    paid.before.reject (failed.prepend paid.writes.control.range)
  cases left : SourceOp.value st.registers st.banks k.ids.head? l <;>
    cases right : rightValue kind (SourceOp.value st.registers st.banks k.ids.head? r) <;>
    rw [left, right] at run
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  · exact Link.ThroughMemory.done (reject run)
  refine Paid.byteWrite (kind := kind) (l := l) (r := r) (rest := rest) paid origin code
    ctrl.entry space move loops out write (bound _ _ left) ?_ ?_ run
  · unfold rightValue at right
    split at right
    · exact bound _ _ right
    cases right
    decide
  intro unary
  simp [rightValue, unary] at right
  exact right

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
