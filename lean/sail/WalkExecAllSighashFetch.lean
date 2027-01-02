import WalkExecAllSighashWrite
import WalkExecAllSighashPosition
import WalkExecAllServiceInitial

/-! After selecting the site, the physical mask and the interpreter cache
  choose the same branch. A hit requires no service call. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BaseOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

open CSource.Sighash BaseOp.Sighash

variable {svc : Link.Services} {effects : ReleaseControl.Effects State}
  {defs : List Routine} {flag : UInt8} {row : Fin 7} {d : Digest}

def sighashOutput (ctx : VM.Context) (b flag : UInt8) (st : State) :=
  (cached (sighashProvider ctx) st.cache flag).bind fun (d, cache) =>
    writeValue {st with cache} b d.val

theorem BaseHandler.sighashFetch
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : CacheCode (loadLinked e.text 0) sites.base)
    (store : DigitsWrite (loadLinked e.text 0) sites.base writer)
    (write : StepWriter e lengths storage writer)
    (abi : BaseArgs e.v t e.start b 423)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (installed : InstalledServices e svc)
    (cache : SighashCache e.domain t m st.cache)
    (ok : (VM.CCrypto.sighashSlot flag).toNat < 7)
    (live : BaseOp.Sighash.Live e.domain t u (e.start+423) m
      ⟨(VM.CCrypto.sighashSlot flag).toNat, ok⟩)
    (byte : rv.mask (u 11) 255 = flag.toNat)
    (position : u 12 = rv.signed 32 st.cache.site.toNat)
    (hit : Link.AtPC e.text e.domain s fuel
      (if st.cache.mask &&& (1 <<< VM.CCrypto.sighashSlot flag) != 0 then
        sites.base+493 else sites.base+498) u m) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (sighashOutput svc.context b flag st)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  unfold sighashOutput
  split at hit
  · rename_i found
    obtain ⟨lookup, value⟩ := cache.hit (sighashProvider svc.context) flag ok found
    rw [lookup, Option.bind_some]
    exact handler.sighashWrite code store write abi ready caller live hit value
  rename_i absent
  have machine := handler.machine abi ready.state.budget
  have table := installed.table.current ready.kept
  have field : readLE m 8 (t 10+8) = readLE e.initial 8 (e.v 10+8) := by
    rw [abi.machine]
    exact read_same _ _ fun i lo hi => ready.metadata.pointer i (.inl ⟨lo,hi⟩)
  have image := handler.move.image
  obtain ⟨_, active, step, call⟩ :=
    code.invoke (svc := svc) (site := st.cache.site) (flag := flag) image hit live byte position
      machine.mapped machine.room field table.cryptoRoom table.cryptoSlots table.user table.sighash
  refine Link.ThroughServices.call step call ?_
  intro back r a valid mem held status written
  let reply := (svc.context.sighash st.cache.site.toNat flag).getD []
  have returned := code.resume handler.links.entry.toLayout image active cache valid mem held
    status written machine.above machine.mapped machine.room
  obtain ⟨success, bytes⟩ := sighashProvider.reply svc.context st.cache.site flag
  by_cases good : reply.length = 32
  · rw [if_pos good] at returned
    rw [BaseOp.Sighash.bit.ofByte] at returned
    obtain ⟨_, resumed, next⟩ := returned
    have called : (sighashProvider svc.context st.cache.site flag).isSome = true :=
      success.trans (decide_eq_true good)
    obtain ⟨d, called⟩ := Option.isSome_iff_exists.mp called
    have output := SighashCache.outputWrites written
    rw [← bytes d called] at written
    obtain ⟨nextCache, lookup, updated, value⟩ := cache.miss ok absent d called written
    rw [lookup, Option.bind_some]
    have changed := (SighashCache.publishRAM.writes t a
      (st.cache.mask ||| (1 <<< VM.CCrypto.sighashSlot flag))).trans output
    obtain ⟨after, saved⟩ := handler.sighashCache abi ready caller changed updated
    exact handler.sighashWrite code store write abi after saved resumed next value
  rw [if_neg good] at returned
  have failed : sighashProvider svc.context st.cache.site flag = none := by
    cases eq : sighashProvider svc.context st.cache.site flag with
    | none => rfl
    | some d => exact (good ((congrArg List.length (bytes d eq).symm).trans d.property)).elim
  have miss : cached (sighashProvider svc.context) st.cache flag = none := by
    simp only [cached, dif_pos ok, if_neg absent, failed]
    rfl
  rw [miss]
  exact Link.ThroughServices.done (handler.sighashFailed abi ready caller
    (SighashCache.outputWrites written) returned)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
