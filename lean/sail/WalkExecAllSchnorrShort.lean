import WalkExecAllSchnorrEntry

/-! The compact argument reader is separate from the program reader.
Nibble 15 follows the same invalid-selector path as an explicit byte 15. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z h : RAM} {lengths storage slots pos cursor : Nat} {x y : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy take reader writer cell : Nat}

theorem BaseHandler.shortRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (short : ShortCode e.text e.start byte policy)
    (code : PolicyOp.Schnorr.ReadCode e.text e.bytes e.addr policy sites.operand)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos 0x54 (x::y::rest)
      st s a z work calls cursor w) :
    SchnorrRead e lengths storage policy k (pos+3) (0xb0+x/16) (x%16) (y/16) (y%16)
      rest st s a work calls cursor := by
  have entry := handler.ctrl.entry
  obtain ⟨t, h, _, resume, call, writes, current, hit⟩ := handler.shortEntry short paid
  obtain ⟨stack, machine, input⟩ := shortInputs call resume entry handler.space current.budget
  have before := writes.before.trans paid.writes
  have ordinal := (before.ordinal entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  have := input.rom
  have := machine.above
  have := resume.top
  have := call.reader
  have state := current
  rw [handler.origin] at state code
  have resolve {start offset : Nat} {sel : UInt8} (inside : offset+16 ≤ 592) :
      PolicyOp.Schnorr.Resolve e.text e.domain s t (e.start+595) start sites.source offset h sel
        (SourceOp.value st.registers st.banks k.ids.head? sel) :=
    paid.data.2.resolveSpanWith handler.ctrl handler.move handler.access handler.space handler.arena
      handler.gap handler.endPtr handler.rom before.control.range ordinal
      (by omega) (.inr (by omega)) resume.machine state inside
  obtain ⟨m, scratch, result⟩ := code.run handler.move.move.reader
    handler.move.move.entry handler.move.image hit stack call.kind machine
    input.header input.above input.below input.wire input.input input.apart state.rom.toRodata
    (by omega)
    (x := SourceOp.value st.registers st.banks k.ids.head? (x%16))
    (y := SourceOp.value st.registers st.banks k.ids.head? (y/16))
    (z := SourceOp.value st.registers st.banks k.ids.head? (y%16))
    (resolve (by decide)) (resolve (by decide)) (resolve (by decide))
  have keep (i : Nat) (away : i < t 2-640 ∨ t 2+48 ≤ i) : m i = h i :=
    scratch i (by unfold PolicyOp.base; omega) (by omega)
  have saved : WalkSpills e.v m h := fun i area => keep i (by omega)
  have changed : ReadStep e.v m h := fun i area _ _ => keep i (by omega)
  have read : ReadStep e.v m a :=
    fun i area cur fee => (changed i area cur fee).trans (before i (by omega) cur fee)
  have reject (failed : PolicyOp.Answer e.text e.domain s t (e.start+595) m false) :
      e.result none s := by
    have ctrl := handler.control
    have status := resume.resume saved failed
    exact paid.before.reject ⟨_, read.range,
      (status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
        ctrl.finish.status ctrl.finish.exit ctrl.finish.image⟩
  unfold SchnorrRead
  cases key : SourceOp.value st.registers st.banks k.ids.head? (x%16) <;> rw [key] at result
  · exact reject result
  cases sig : SourceOp.value st.registers st.banks k.ids.head? (y/16) <;> rw [sig] at result
  · exact reject result
  cases msg : SourceOp.value st.registers st.banks k.ids.head? (y%16) <;> rw [msg] at result
  · exact reject result
  obtain ⟨fuel, u, i, j, d, active, budget, _, spans⟩ := result
  refine ⟨h, t, m, u, fuel, i, j, d, _, resume, saved, read, ?_, active, budget, spans⟩
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have := entry.top
  have := entry.high
  have := entry.machine
  have ready := paid.writeState (args := [x,y]) (rest := rest) entry
    handler.space handler.arena (Nat.zero_le _) read (by
      rw [free]
      apply readArgs (args := []) current entry handler.origin handler.space changed
      · exact current.budget.keep fun i lo _ => keep i (by omega)
      exact (read_same _ _ fun i lo _ => keep i (by omega)).trans current.driver.current.position)
  rw [free] at ready
  exact ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
