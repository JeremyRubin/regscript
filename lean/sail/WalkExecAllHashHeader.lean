import ExecHashHeader
import WalkExecAllBaseSource

/-! The packed HASH header consumes one or two bytes. The remaining
  selector list starts at the resulting cursor, with the dispatch
  budget and the walker's return words unchanged. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {v : Registers} {m z : RAM}
  {lengths storage slots pos cursor width count : Nat} {b : UInt8} {bs pre tail : Bytes}
  {work : Work} {calls : UInt32} {policy take reader writer cell : Nat}
  {site : BatchId.Site} {sites : BaseSites}

theorem WriteState.hashRead
    (ready : WriteState e lengths storage k pos bs st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (abi : BaseArgs e.v v e.start b) :
    let p := e.caller 11+(e.activation.origin e.dir)
    let len := pos+bs.length
    v 2 ≤ v 11 ∧ (p+len ≤ HashOp.base v ∨ v 2 ≤ p) ∧
      Mapped e.domain 24 (v 11) ∧ Mapped e.domain len p ∧
      OperandReader (v 11) p len m bs := by
  have entry := handler.ctrl.entry
  have driver := ready.state.driver
  have data := driver.data.source driver.bounds
  have stop := driver.bounds.2
  simp only [Scope.reader] at stop
  have := handler.space.wire
  have := handler.space.room
  have := abi.sp
  dsimp only
  rw [abi.reader]
  refine ⟨by omega, by unfold HashOp.base; omega,
    fun i lo hi => entry.stack i (by omega) (by omega), ?_, ?_⟩
  · exact fun i lo hi => data.bytes.mapped i lo
      (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left data.window.2 _))
  have current : OperandReader (e.v 2+10088) (e.caller 11+(e.activation.origin e.dir))
      (pos+bs.length) m ((k.reader e.activation e.dir pos bs).rest e.program) :=
    data.operand driver.current entry
  rw [ready.head] at current
  exact current

theorem WriteState.hashAdvance
    (ready : WriteState e lengths storage k pos (pre++tail) st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (abi : BaseArgs e.v v e.start b)
    (input : OperandReader (v 11) (e.caller 11+(e.activation.origin e.dir)) (pos+(pre++tail).length) z tail)
    (writes : HashOp.HeaderWrites v z m) :
    WriteState e lengths storage k (pos+pre.length) tail st z work calls cursor ∧
      WalkSpills e.v z m := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have := abi.sp
  have := abi.reader
  have := handler.space.room
  unfold HashOp.HeaderWrites HashOp.base at writes
  have read : ReadStep e.v z m := fun i area pos _ => writes i (by omega) (by omega)
  have budget := ready.state.budget.keep (a := z) (fun i lo _ => writes i (by omega) (by omega))
  have position := input.pos
  rw [abi.reader, List.length_append, ← Nat.add_assoc, Nat.add_sub_cancel] at position
  refine ⟨⟨readArgs ready.state entry handler.origin handler.space read budget position,
    ready.frames.read entry read rfl, ready.root, Scope.readArgs ready.head,
    read.inactive entry ready.idle, read.stream entry ready.stream, ready.remaining, ready.bound,
    ready.words.keep (fun i lo _ => writes i (by omega) (by omega)),
    ready.kept.store read.range.store, ready.metadata.control entry read.range, ready.backed,
    handler.ctrl.keep (ticks := 0) (cost := 0) ready.cells read.range (Nat.zero_le _)⟩, ?_⟩
  exact fun i live => writes i (by omega) (by omega)

theorem WriteState.hashHeader
    (ready : WriteState e lengths storage k pos bs st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (abi : BaseArgs e.v v e.start b)
    (fields : ReleaseHashFields.read ReleaseHashFields.byte bs = some ((width,count),tail))
    (input : OperandReader (v 11) (e.caller 11+(e.activation.origin e.dir)) (pos+bs.length) z tail)
    (writes : HashOp.HeaderWrites v z m) :
    WriteState e lengths storage k (pos+ReleaseHashFields.headerSize count) tail st z work calls cursor ∧
      WalkSpills e.v z m := by
  obtain ⟨fits, rest⟩ := ReleaseHashFields.consumed fields
  let pre := bs.take (ReleaseHashFields.headerSize count)
  have split : bs = pre++tail := by rw [rest]; exact (List.take_append_drop _ _).symm
  have size : pre.length = ReleaseHashFields.headerSize count := by
    unfold pre
    rw [List.length_take, Nat.min_eq_left fits]
  rw [split] at ready input
  rw [← size]
  exact ready.hashAdvance handler abi input writes

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
