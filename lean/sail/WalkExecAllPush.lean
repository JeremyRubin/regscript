import WalkExecAllMovePushModel
import WalkExecMovePush
import WalkExecAllMove
import WalkExecAllOrdinarySteps

/-! The implicit push destination shares the ordinary source and fee
  checks. Only a successful read with sufficient credit can invoke
  the bank writer. Its input includes the borrowed bytes and pointer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge

variable {e : Main} {lengths storage : Nat}
  {l : BatchId.Site} {policy take reader byte operand source writer cell push : Nat}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

def PushBody (e : Main) (lengths storage : Nat) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (policy push : Nat) :=
  ∀ {k pos sel rest st s a z work calls cursor w xs t u m ptr},
    Paid e (invariant e (Cells e lengths storage)) k pos 0xbf (0x15::sel::rest)
      st s a z work calls cursor w →
    SourceOp.value st.registers st.banks k.ids.head? sel = some xs →
    VM.units xs.length ≤ (dispatchState st).remaining →
    SourcePointer e a lengths storage st xs ptr →
    ReadStep e.v m a →
    MoveAtPush e.text e.domain s e.v w t u e.caller e.pc e.site e.owner e.start policy push m ptr xs →
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      (bodyCost (Batch.unitCost work) (VM.units xs.length)) (calls+1)
      (k.reader e.dir (pos+3) rest) [] →
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (pushHead {dispatchState st with remaining :=
        (dispatchState st).remaining - VM.units xs.length} xs)
      (e.live (invariant e (Cells e lengths storage)) k (pos+3) rest)

theorem PushBody.step {slots : Nat} {k : Scope} {pos : Nat} {sel : UInt8} {rest : Bytes}
    (body : PushBody e lengths storage effects defs policy push)
    (ctrl : Control e (Cells e lengths storage)) (address : e.addr = 0x1b078)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (dispatch : MoveCode e.text e.start byte policy)
    (linked : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (route : PushOp.Route (loadLinked e.text 0) writer push)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(4080+15*e.width) < 2^64)
    (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length) (model : PushEffects effects) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos 0xbf [0x15,sel] rest := by
  intro st s a z work calls cursor w paid
  have op := paid.op
  have head := paid.before.head
  change (k.reader e.dir pos (0xbf::0x15::sel::rest)).rest e.program = 0xbf::0x15::sel::rest at head
  have tail := Suspended.rest_after head
  have writes := paid.writes.control.range
  have reads : OperandReads e.text e.domain e.v z st.registers st.banks :=
    OperandReads.keep (ctrl.reads paid.data.2) writes
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  have ordinal := (paid.writes.ordinal ctrl.entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  rw [address] at op code
  rw [model, moveToBank.eq _ _ (dispatchState st) paid.data.2.clean]
  cases value : SourceOp.value (dispatchState st).registers (dispatchState st).banks k.ids.head? sel with
  | none =>
    have fail := op.missingMove code dispatch linked access ctrl.entry space reads (by decide)
      (by rw [ordinal]; exact value) tail
    exact Link.ThroughMemory.done (paid.before.reject (fail.prepend writes))
  | some xs =>
    rw [Option.bind_some]
    split
    · rename_i enough
      have spans : ReadsPointer e.text e.domain e.v z sel xs
          (SourcePointer e a lengths storage st xs) :=
        paid.data.2.resolve ctrl.entry space rom arena gap endPtr writes ordinal value
      obtain ⟨t, u, m, ptr, pointer, hit, changes, state⟩ :=
        op.pushMove dispatch linked access route ctrl.entry space spans
          (by decide) (by decide) (balance ▸ enough) tail
      obtain ⟨first, arg⟩ := Scope.readByte head
      obtain ⟨kind, last⟩ := Scope.readByte arg
      simp only [List.cons_append, List.nil_append] at state
      rw [first, kind, (Scope.readByte last).1, ← address] at state
      exact body paid value enough pointer (fun i stack pos fee =>
        (changes i stack pos fee).trans (paid.writes i (by omega) pos fee)) hit state
    · rename_i short
      have fail := op.shortMove (xs := xs) code dispatch linked access ctrl.entry space reads
        (by decide) (by rw [ordinal]; exact value)
        (by rw [← balance]; exact Nat.lt_of_not_ge short) tail
      exact Link.ThroughMemory.done (paid.before.reject (fail.prepend writes))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
