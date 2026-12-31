import WalkExecAllBaseSource

/-! A segment selector consumes one byte from the active reader.
  This cursor write neither debits the meter nor dispatches a new opcode. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {scope : Scope} {st : State} {v : Registers} {m : RAM}
  {lengths storage slots pos cursor : Nat} {sel : UInt8} {bs : Bytes}
  {work : Work} {calls : UInt32} {policy take rd writer cell : Nat}
  {site : BatchId.Site} {sites : BaseSites}

theorem BaseHandler.residentReads {k : Scope} {rest : Bytes}
    (handler : BaseHandler e lengths storage slots site policy take rd sites writer cell)
    (external : readLE e.initial 8 e.workspace = 0)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor) :
    readLE m 8 e.workspace = 0 := by
  have := handler.gap
  have machine := handler.arena.safe.2
  have backing := ready.cells.backing.workspace
  rw [ready.cells.backing.address] at backing
  unfold workspaceSize at *
  refine (read_same _ _ ?_).trans external
  intro i lo hi
  exact ready.kept i ⟨by omega, by omega, by omega, by omega⟩ (by omega)

theorem WriteState.segmentRead
    (ready : WriteState e lengths storage scope pos bs st m work calls cursor)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (reader : v 11 = e.v 2+10088) :
    Mapped e.domain 24 (v 11) ∧
    Mapped e.domain (pos+bs.length) (e.caller 11+(e.activation.origin e.dir)) ∧
    OperandReader (v 11) (e.caller 11+(e.activation.origin e.dir)) (pos+bs.length) m bs := by
  have state := ready.state.driver
  have data := state.data.source state.bounds
  have := entry.low
  rw [reader]
  refine ⟨fun r lo hi => entry.stack r (by omega) (by omega), ?_, ?_⟩
  · have window := data.window
    exact fun r lo hi => data.bytes.mapped r lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left window.2 _))
  have active : OperandReader (e.v 2+10088) (e.caller 11+(e.activation.origin e.dir))
      (pos+bs.length) m ((scope.reader e.activation e.dir pos bs).rest e.program) :=
    data.operand state.current entry
  rw [ready.head] at active
  exact active

theorem WriteState.segmentAdvance
    (ready : WriteState e lengths storage scope pos (sel::bs) st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take rd sites writer cell)
    (reader : v 11 = e.v 2+10088) :
    WriteState e lengths storage scope (pos+1) bs st
      (OperandReader.advance (v 11) (pos+(sel::bs).length) (sel::bs) 1 m) work calls cursor := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  let a := OperandReader.advance (v 11) (pos+(sel::bs).length) (sel::bs) 1 m
  have same (r : Nat) (away : r < e.v 2+10104 ∨ e.v 2+10112 ≤ r) : a r = m r :=
    store_outside _ _ _ _ r (by omega)
  have read : ReadStep e.v a m := fun r _ away _ => same r away
  have budget := ready.state.budget.keep (a := a) (fun r lo hi => same r (by omega))
  refine ⟨?_, ready.frames.read entry read rfl, ready.root, (Scope.readByte ready.head).2,
    read.inactive entry ready.idle, read.stream entry ready.stream, ready.remaining, ready.bound,
    ready.words.keep (fun r lo hi => same r (by omega)), ready.kept.store read.range.store,
    ready.metadata.control entry read.range, ready.backed,
    handler.ctrl.keep (ticks := 0) (cost := 0) ready.cells read.range (Nat.zero_le _)⟩
  apply readArgs (args := [sel]) ready.state entry handler.origin handler.space read budget
  have fits := (ready.segmentRead entry reader).2.2.fits
  unfold a OperandReader.advance
  rw [reader, Nat.add_sub_cancel]
  exact read_store _ _ _ _ (by simp only [List.length_cons] at fits; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
