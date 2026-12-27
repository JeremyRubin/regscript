import ExecPolicyUnpack
import WalkExecAllPackModel
import WalkExecAllPackRead
import WalkExecAllPairWrite
import WalkExecAllSizeWrite
import WalkExecAllOrdinarySteps

/-! UNPACK checks the requested representation before debiting. The
  signed comparison may resume on a new CPU, with the original source
  and all caller data intact. Every successful conversion writes a word. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 250000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {lengths storage slots pos : Nat}
  {b sel format : UInt8} {rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy slice product bank take reader writer cell word decode encode : Nat}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

private theorem invalidFormat {xs : Bytes} (bad : 2 < format.toNat) :
    ReleaseWords.unpack format xs = none := by
  have h0 : format ≠ 0 := by rintro rfl; contradiction
  have h1 : format ≠ 1 := by rintro rfl; contradiction
  have h2 : format ≠ 2 := by rintro rfl; contradiction
  unfold ReleaseWords.unpack
  split <;> first | contradiction | rfl

theorem BaseHandler.unpack
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (route : PolicyOp.Words.Route e.text e.bytes e.addr policy)
    (write : StepWriter e lengths storage writer)
    (read : PolicyOp.Pack.ReadCode (loadLinked e.text 0) policy sites.operand sites.byte)
    (code : PolicyOp.Unpack.Code (loadLinked e.text 0) policy decode encode word)
    (decoder : PolicyOp.Unpack.Decode e.text decode) (encoder : PolicyOp.Unpack.Encode e.text encode)
    (put : PolicyOp.WriteWord.Code (loadLinked e.text 0) word writer)
    (model : PackEffects effects) (family : b.toNat/16 = 11) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [45,sel,format] rest := by
  intro st s a z work calls cursor w paid
  have input := handler.packRead (kind := 45) (sel := sel) (format := format) (rest := rest)
    packed route read family (by decide) paid
  rw [model.unpack _ _ _ _ _ (dispatchState st) family paid.data.2.clean, unpackResult]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? sel).bind fun xs =>
    (ReleaseWords.unpack format xs).bind fun x =>
      packWrite (dispatchState st) b (ReleaseWords.word x.toNat) xs.length) _
  cases source : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    rw [source] at input
    exact Link.ThroughMemory.done input
  | some xs =>
    rw [source] at input
    dsimp only at input
    rw [Option.bind_some]
    by_cases bad : 2 < format.toNat
    · rw [if_pos ⟨by decide, bad⟩] at input
      rw [invalidFormat bad]
      exact Link.ThroughMemory.done input
    rw [if_neg (fun both => bad both.2)] at input
    obtain ⟨t, m, u, _, p, caller, sp, machine, _, dst, changed, ready, active, data,
      span, retained, valid, hit⟩ := input
    obtain ⟨tag, _, bound⟩ := valid (by decide)
    have run := code.run handler.move.move.entry.toLayout handler.move.image decoder encoder
      hit active data span retained tag bound
    apply Link.ThroughMemory.bind run
    rintro back ⟨h, scratch, out⟩
    have := active.stack.top
    have entry := handler.ctrl.entry
    have same : ReadStep e.v h m := fun i away _ _ => scratch i (by omega)
    have live := ready.scratch (z := h) entry handler.space handler.arena handler.origin
      (fun i away => scratch i (by omega))
    have spills : WalkSpills e.v h m := fun i area => scratch i (by omega)
    have reject (failed : PolicyOp.Answer e.text e.domain back t (e.start+357) h false) :
        e.result none back := by
      have ctrl := handler.control
      have status := caller.packedPolicyStatus ctrl.effect spills failed
      exact ⟨h, (status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
        ctrl.finish.status ctrl.finish.exit ctrl.finish.image, live.kept, by simp⟩
    cases convert : ReleaseWords.unpack format xs with
    | none =>
      rw [convert] at out
      exact Link.ThroughMemory.done (reject out)
    | some x =>
      rw [convert] at out
      dsimp only at out
      rw [Option.bind_some, packWrite]
      have := dispatchState.balance paid.before.balance.symm paid.funded
      by_cases short : (dispatchState st).remaining < packFee xs.length
      · rw [if_pos short]
        rw [if_pos (by omega)] at out
        exact Link.ThroughMemory.done (reject out)
      rw [if_neg short]
      rw [if_neg (by omega)] at out
      obtain ⟨kept, meter, charged⟩ := policyMeter (next := bodyCost (Batch.unitCost work)
        (packFee xs.length)) entry machine spills (same.trans changed) live.state
      obtain ⟨_, r, written, state, call, depth, resume⟩ :=
        sizeWrite out caller sp machine dst kept charged entry handler.space handler.origin
          handler.control put
      have current := paid.writeState (args := [45,sel,format]) (rest := rest) entry
        handler.space handler.arena (Nat.le_of_not_lt short) (written.trans meter) state
      have len : (ReleaseWords.word x.toNat).length = 8 := by simp [ReleaseWords.word]
      exact WriteOutcome.finish (effects := effects) (defs := defs) (write current call depth
        (fun _ => .inl ⟨Nat.le_refl _, by omega⟩) (by omega)) handler.control entry resume

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
