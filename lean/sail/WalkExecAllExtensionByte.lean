import WalkExecAllExtensionEntry
import WalkExecAllExtensionWords
import VerifierOperandReader

/-! An execution read stages one byte below the extension's saved
  registers and advances the actual operand reader. The same return
  contract covers short and split stack-offset address calculations. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

variable {pc ret dst : Nat} {tag : UInt8} {v : Registers}

theorem ExtensionEntry.field
    (h : ExtensionEntry e lengths storage k pos (tag::rest) b st s a m work calls cursor pc w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (limit : dst < 3800)
    (kept : Preserved (put u 1 (address ret)) v) (link : v 1 = address ret) (rd : v 10 = t 11)
    (out : v 11 = ExtensionOp.base t+dst)
    (hit : Link.AtPC e.text e.domain s fuel sites.byte v m)
    (test : ∀ r, r 10 = 1 → runSegment (loadLinked e.text 0) rv 1 ret r =
      .tail (address (ret+1)) r) :
    ∃ q z, ExtensionEntry e lengths storage k (pos+1) rest b st s a z work calls cursor (ret+1)
      w t q ∧ readLE z 1 (ExtensionOp.base t+dst) = tag.toNat := by
  have sp := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.frame.stack.fits 2
  have := h.reader
  have := handler.space.wire
  have endPC := h.ready.state.driver.bounds.2
  change e.activation.origin e.dir + (pos + (tag::rest).length) ≤ e.program.length at endPC
  obtain ⟨header, wire, input⟩ := h.ready.segmentRead handler.ctrl.entry h.reader
  obtain ⟨q, saved, ok, back, _, slot⟩ := operand_byte handler.links.leaf hit link rd out
    header wire input (by omega) (by omega) (by omega)
  have next := back.then_tail handler.move.image (by decide) (test _ ok)
  let z := storeLE (OperandReader.advance (t 11) (pos+(tag::rest).length) (tag::rest) 1 m)
    1 (ExtensionOp.base t+dst) tag.toNat
  have same (i : Nat) (away : i ≠ ExtensionOp.base t+dst)
      (cursor : i < t 11+16 ∨ t 11+24 ≤ i) : z i = m i := by
    unfold z OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]
  have entry := handler.ctrl.entry
  have current := (h.ready.segmentAdvance handler h.reader).scratch entry handler.space
    handler.arena handler.origin (z := z) (fun i away => store_outside _ _ _ _ _ (by omega))
  have regs := kept.trans saved
  refine ⟨q, z, ⟨current, h.caller.keep (fun i live => same i (by omega) (by omega)),
    fun i area rel outside => (same i (by omega) (by omega)).trans (h.before i area rel outside),
    h.machine, h.reader, h.dst, (h.frame.put 1 (address ret) (by decide)).keep regs (fun i lo hi => same i (by omega) (by omega)),
    (regs 8 rfl).trans h.state, (regs 9 rfl).trans h.dest, (regs 20 rfl).trans h.table,
    (regs 18 rfl).trans h.rd, (regs 19 rfl).trans h.execute, _, next⟩, slot⟩

theorem ExtensionEntry.readField {fail : Nat}
    (h : ExtensionEntry e lengths storage k pos (tag::rest) b st s a m work calls cursor pc w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (call : Extended.ByteCall (loadLinked e.text 0) sites.byte pc dst fail) (limit : dst < 3800) :
    ∃ q z, ExtensionEntry e lengths storage k (pos+1) rest b st s a z work calls cursor (pc+5)
      w t q ∧ readLE z 1 (ExtensionOp.base t+dst) = tag.toNat := by
  obtain ⟨_, hit⟩ := h.hit
  have setup := call.setup rv u
  rw [RV64.Replay.direct_call call.call] at setup
  have next := hit.then_tail handler.move.image (by decide) setup
  have := h.frame.stack.top
  have := h.frame.stack.fits 2
  refine h.field handler limit ?_ (ret := pc+4) rfl ?_ ?_ next ?_
  · intro i quiet
    have ne₁ : i ≠ 10 := by rintro rfl; contradiction
    have ne₂ : i ≠ 11 := by rintro rfl; contradiction
    simp only [Extended.loadArgs, put, if_neg ne₁, if_neg ne₂]
  · change rv.plus (u 18) 0 = _
    rw [h.rd]
    exact Nat.mod_eq_of_lt (h.frame.stack.fits 11)
  · change rv.plus (u 2) dst = _
    rw [h.frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  intro r ok
  rw [call.test, ok, if_neg (by decide)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
