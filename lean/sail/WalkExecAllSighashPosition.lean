import WalkExecAllReadMemory
import ExecSighashProbe

/-! The active reader has advanced past the two-byte instruction.
  Its base is the main body, while the cached position is relative
  to the beginning of the decoded program. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier CSource.Charge CSource.Sighash

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a m : RAM} {lengths storage slots pos cursor fuel : Nat}
  {b operand flag : UInt8} {work : Work} {calls : UInt32} {rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {cache : Cache}

theorem SighashCache.atMachine {domain : Nat → Prop} {v : Registers}
    (old : SighashCache domain v m cache) (eq : t 10 = v 10) :
    SighashCache domain t m cache := by
  refine ⟨by rw [eq]; exact old.site, by rw [eq]; exact old.mask, ?_⟩
  intro i
  rw [SighashCache.slot, eq]
  exact old.borrow i

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

/-- Both invalidation and publication leave the walker's two saved
    frames intact. The cache in the release state changes with RAM. -/
theorem BaseHandler.sighashCache
    (abi : BaseArgs e.v t e.start b 423)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (same : SighashWrites t a m) (current : SighashCache e.domain t a cache) :
    WriteState e lengths storage k pos rest {st with cache} a work calls cursor ∧
    WalkCaller e.domain e.v w t e.caller e.pc a e.site e.owner := by
  have entry := handler.ctrl.entry
  have machine : SighashWrites e.v a m := by
    unfold SighashWrites at same
    rw [abi.machine] at same
    exact same
  have := entry.top
  have := entry.high
  have := entry.machine
  exact ⟨ready.cached entry handler.arena machine (current.atMachine abi.machine.symm),
    caller.keep (fun i saved => machine i (by omega))⟩

theorem BaseHandler.sighashPosition
    (code : BaseOp.Sighash.CacheCode (loadLinked e.text 0) sites.base)
    (abi : BaseArgs e.v t e.start b 423)
    (ready : WriteState e lengths storage k (pos+2) rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (ok : (VM.CCrypto.sighashSlot flag).toNat < 7)
    (live : BaseOp.ByteCaller e.domain t u (e.start+423) m)
    (byte : rv.mask (u 11) 255 = flag.toNat) (index : u 19 = (VM.CCrypto.sighashSlot flag).toNat)
    (hit : if operand &&& 0x40 == 0 then
        u 12 = 2^64-1 ∧ Link.AtPC e.text e.domain s fuel (sites.base+482) u m
      else Link.AtPC e.text e.domain s fuel (sites.base+375) u m) :
    let position := (VM.codePosition ((e.activation.origin e.dir)+pos) operand).toUInt32
    let i : Fin 7 := ⟨(VM.CCrypto.sighashSlot flag).toNat, ok⟩
    let a := SighashCache.selectRAM t m st.cache position
    let next := st.cache.atSite position
    WriteState e lengths storage k (pos+2) rest {st with cache := next} a work calls cursor ∧
    WalkCaller e.domain e.v w t e.caller e.pc a e.site e.owner ∧
    SighashCache e.domain t a next ∧
    ∃ r n, BaseOp.Sighash.Live e.domain t r (e.start+423) a i ∧ rv.mask (r 11) 255 = flag.toNat ∧
      r 12 = rv.signed 32 next.site.toNat ∧
      Link.AtPC e.text e.domain s n
        (if next.mask &&& (1 <<< VM.CCrypto.sighashSlot flag) != 0 then sites.base+493
          else sites.base+498) r a := by
  intro position i a next
  have entry := handler.ctrl.entry
  have image := handler.move.image
  have := entry.low
  have := entry.top
  have := entry.high
  have := entry.room
  have machine := abi.machine.trans entry.machine
  have := abi.sp
  have := abi.reader
  have rd : Mapped e.domain 24 (t 11) := fun j lo hi => entry.stack j (by omega) (by omega)
  have mapped : Mapped e.domain 352 (t 10) := by rw [machine]; exact entry.mapped
  have room : t 10+352 ≤ 2^64 := by omega
  have data : readLE m 8 (t 11) = e.caller 11+(e.activation.origin e.dir) := by
    rw [abi.reader]
    exact ready.state.driver.current.pointer
  have offset : readLE m 8 (t 11+16) = pos+2 := by
    rw [abi.reader]
    exact ready.state.driver.current.position
  have origin : readLE m 8 (t 10+72) = e.caller 11 := by
    rw [abi.machine]
    exact ready.state.driver.data.programBase
  obtain ⟨_, _, located, compare⟩ := code.positioned (offset := (e.activation.origin e.dir)+pos)
    image hit live byte index rd (by omega) mapped room data offset origin (by omega)
  have old := ready.metadata.cache.atMachine abi.machine
  have selected : SighashCache e.domain t a next := old.select position
  obtain ⟨state, saved⟩ := handler.sighashCache abi ready caller
    (SighashCache.selectRAM.writes t m st.cache position) selected
  exact ⟨state, saved, selected, code.probe image compare located ok old (by omega) mapped room⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
