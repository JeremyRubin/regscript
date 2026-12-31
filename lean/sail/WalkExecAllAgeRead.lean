import WalkExecAllBankAged
import WalkExecAllSegmentCursor
import ExecBankCursorWords

/-! An age operand can advance the reader and use bank-local scratch. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {v w u : Registers}
  {m a z : RAM} {lengths storage slots pos cursor pc start id op fuel : Nat}
  {b tag : UInt8} {work : Work} {calls : UInt32} {bs tail rest : Bytes}
  {age : Option BankAge} {bank : ReleaseMachine.Bank}
  {policy take reader writer cell : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem WriteState.ageRead
    (ready : WriteState e lengths storage k pos bs st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m) :
    Mapped e.domain 24 (v 11) ∧
    Mapped e.domain (pos+bs.length) (e.caller 11+(e.activation.origin e.dir)) ∧
    OperandReader (v 11) (e.caller 11+(e.activation.origin e.dir)) (pos+bs.length) m bs ∧
    (e.caller 11+(e.activation.origin e.dir)+(pos+bs.length) ≤ BankOp.base v ∨
      v 2 ≤ e.caller 11+(e.activation.origin e.dir)) := by
  have entry := handler.ctrl.entry
  have state := ready.state.driver
  have data := state.data.source state.bounds
  have := entry.low
  have window := data.window
  rw [caller.reader]
  refine ⟨fun r lo hi => entry.stack r (by omega) (by omega), ?_, ?_, ?_⟩
  · exact fun r lo hi => data.bytes.mapped r lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left window.2 _))
  · have active : OperandReader (e.v 2+10088) (e.caller 11+(e.activation.origin e.dir))
        (pos+bs.length) m ((k.reader e.activation e.dir pos bs).rest e.program) :=
      data.operand state.current entry
    rw [ready.head] at active
    exact active
  have inside : e.caller 11+(e.activation.origin e.dir)+(pos+bs.length) ≤ e.v 2-4000 ∨
      e.v 2+22576 ≤ e.caller 11+(e.activation.origin e.dir) :=
    data.bytes.outside.imp_left (Nat.le_trans (Nat.add_le_add_left window.2 _))
  have := caller.sp
  unfold BankOp.base
  omega

theorem WriteState.ageAdvance
    (ready : WriteState e lengths storage k pos bs st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m)
    (suffix : rest <:+ bs) (readPos : readLE a 8 (v 11+16) = pos+bs.length-rest.length)
    (same : ∀ i, (i < v 11+16 ∨ v 11+24 ≤ i) →
      (i < BankOp.base v ∨ v 2 ≤ i) → a i = m i) :
    SliceCaller e v pc b a ∧
    WriteState e lengths storage k (pos+bs.length-rest.length) rest st a work calls cursor := by
  obtain ⟨args, rfl⟩ := suffix
  rw [show pos+(args++rest).length-rest.length = pos+args.length by simp; omega] at readPos ⊢
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have := caller.sp
  have := caller.reader
  have := handler.space.room
  unfold BankOp.base at same
  have read : ReadStep e.v a m := fun i area rd _ => same i (by omega) (by omega)
  have budget := ready.state.budget.keep (a := a) (fun i lo hi => same i (by omega) (by omega))
  refine ⟨caller.keep (fun i live => same i (by omega) (by omega)), ?_, ready.frames.read entry read rfl,
    ready.root, Scope.readArgs ready.head, read.inactive entry ready.idle, read.stream entry ready.stream,
    ready.remaining, ready.bound, ready.words.keep (fun i lo hi => same i (by omega) (by omega)),
    ready.kept.store read.range.store, ready.metadata.control entry read.range, ready.backed,
    handler.ctrl.keep (ticks := 0) (cost := 0) ready.cells read.range (Nat.zero_le _)⟩
  apply readArgs (args := args) ready.state entry handler.origin handler.space read budget
  rw [caller.reader] at readPos
  exact readPos

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
