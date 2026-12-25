import WalkExecAllUnaryModel
import WalkExecUnaryCall
import WalkExecAllUnaryWrite
import WalkExecAllValueWriter
import WalkExecAllMoveStep

/-! Packed kind 3 is a success marker. Only NOT reaches this handler.
  The charge depends on the input length. The result is one word. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {lengths storage pos : Nat} {b kind sel : UInt8}
  {rest : Bytes} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader byte operand source putBool writer cell : Nat}

theorem Scope.packedCursor {activation : Activation} {dir : ReleaseControl.Directory} {program : Bytes}
    (head : (k.reader activation dir pos (b::kind::sel::rest)).rest program = b::kind::sel::rest) :
    ((((k.reader activation dir pos (b::kind::sel::rest)).afterId program).afterId program).afterId program) =
      k.reader activation dir (pos+1+2) rest := by
  obtain ⟨header, rest1⟩ := Scope.readByte head
  obtain ⟨tag, rest2⟩ := Scope.readByte rest1
  rw [header, tag, (Scope.readByte rest2).1]

theorem Control.packedNot (ctrl : Control e (Cells e lengths storage))
    (address : e.addr = 0x1b078)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (dispatch : MoveCode e.text e.start byte policy)
    (linked : PolicyOp.Unary.Linked e.text e.bytes e.addr policy operand source putBool)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (put : PolicyOp.PutBool.Code (loadLinked e.text 0) putBool writer)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (model : NotEffects effects)
    (write : ValueWriter e lengths storage effects defs writer)
    (family : b.toNat / 16 = 11) :
    PaidStep e (invariant e (Cells e lengths storage)) effects defs k pos b (10::sel::rest)
      (effects.ordinary k.ids pos b [10,sel])
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+2) rest) := by
  intro st s a z work calls cursor w paid
  have step := paid.op
  have changes := paid.writes.control.range
  have reads : OperandReads e.text e.domain e.v z st.registers st.banks :=
    OperandReads.keep (ctrl.reads paid.data.2) changes
  rw [address] at step code linked
  have run := step.unaryCall code dispatch linked move access ctrl.entry space
    (Suspended.rest_after paid.before.head) reads family
  rw [paid.writes.ordinal ctrl.entry, paid.before.walk.2.ordinal paid.before.idle] at run
  rw [model _ _ _ _ (dispatchState st) family paid.data.2.clean]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? sel).bind
    fun xs => pricedWrite (dispatchState st) b (notValue xs) (VM.units xs.length)) _
  cases found : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    rw [found] at run
    exact Link.ThroughMemory.done (paid.before.reject (FailedRange.prepend changes run))
  | some xs =>
    simp only [found] at run
    have balance := dispatchState.balance paid.before.balance.symm paid.funded
    have fits : (notValue xs).length ≤ 520 := by rw [notValue.length]; decide
    rw [Option.bind_some, pricedWrite, if_pos fits]
    split
    · rename_i enough
      rw [if_neg (by omega)] at run
      obtain ⟨m, r, t, read, state, saved, args, spills, hit⟩ := run
      rw [← address, Scope.packedCursor paid.before.head] at state
      rw [← address] at code
      obtain ⟨p, u, written, next, call, sp, returned⟩ :=
        unaryWrite hit saved args spills state ctrl.entry space address code linked.code put
      refine write (args := [10,sel]) (rest := rest) (xs := notValue xs) paid call
        (written.trans read) next ⟨by omega, by omega⟩ ?_ fits enough returned
      intro _
      exact .inl ⟨by omega, by rw [notValue.length]; omega⟩
    rw [if_pos (by omega)] at run
    exact Link.ThroughMemory.done (paid.before.reject (run.prepend changes))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
