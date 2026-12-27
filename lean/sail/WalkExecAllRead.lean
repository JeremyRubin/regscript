import WalkExecAllReadModel
import WalkExecAllReadMemory
import WalkExecAllBaseMemory
import WalkExecAllDigitsFinish
import ExecReadStream

/-! READ advances the argument reader before checking the stream.
  A valid request passes the borrowed prefix to the shared writer,
  with the machine cursor already pointing past the consumed bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {m : RAM} {lengths storage slots pos cursor fuel : Nat}
  {b width : UInt8} {work : Work} {calls : UInt32} {rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

private theorem BaseHandler.readStream
    (code : BaseOp.ReadStream (loadLinked e.text 0) sites.base take)
    (store : BaseOp.DigitsWrite (loadLinked e.text 0) sites.base writer)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (mapped : Mapped e.domain 1648 (BaseOp.base t))
    (active : BaseOp.ByteCaller e.domain t u (e.start+248) m) (zero : u 10 = 0)
    (size : readLE m 1 (BaseOp.base t+16) = width.toNat)
    (hit : Link.AtPC e.text e.domain s fuel (sites.base+144) u m) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s (readResult b width st)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  let p := readLE e.initial 8 (e.v 10+40)
  obtain ⟨ptr, total, nonnull, payload, away⟩ := ready.streamView
  have entry := handler.ctrl.entry
  have layout := handler.links.entry.toLayout
  have := entry.top
  have := entry.high
  have := abi.sp
  have := abi.machine
  have machine := abi.machine.trans entry.machine
  have := active.stack.top
  have result := code.run (n := width) (p := p) (pos := cursor) (stream := st.stream)
    layout handler.control.reserve.leaf store hit active zero size mapped
    (fun i lo hi => entry.mapped i (by omega) (by omega))
    (by rw [machine]; exact entry.room) (by omega)
    (by rw [abi.machine]; exact ptr)
    (by rw [abi.machine]; exact ready.stream.size.trans total)
    (by rw [abi.machine]; exact ready.stream.position)
    nonnull payload (fun i lo hi => by
      have byte := (away i lo hi).1
      have := byte.stack
      have := byte.machine
      omega)
  unfold readResult
  split
  · rename_i bad
    rw [if_pos bad] at result
    exact ready.failBase handler.control handler.links caller result
  rename_i good
  rw [if_neg good] at result
  obtain ⟨r, call⟩ := result
  let a := BaseOp.ReadStream.after t m p cursor width.toNat st.stream.length
  have current := handler.consume ready abi (p := p) (n := width.toNat) (by omega)
  have saved : WalkCaller e.domain e.v w t e.caller e.pc a e.site e.owner :=
    caller.keep (fun i spills => BaseOp.ReadStream.outside i (by omega) (by omega))
  have invoke : WriteCall e s r a writer (sites.base+423) (b.toNat%16) (p+cursor)
      (st.stream.take width.toNat) :=
    ⟨call.fits, call.link, call.arg.trans abi.machine, call.dst.trans abi.dst,
      call.ptr, call.len, call.value, call.hit⟩
  have source : WriterSource e r (p+cursor) (st.stream.take width.toNat) := by
    intro _
    refine .inr (.inr (.inr (.inl ?_)))
    intro i lo hi
    rw [List.length_take] at hi
    exact away i lo (by omega)
  have fits : (st.stream.take width.toNat).length ≤ 520 := by
    rw [List.length_take]
    have := width.toNat_lt
    omega
  have := call.sp
  apply WriteOutcome.finish (write current invoke (by omega) source fits) handler.control entry
  intro back z ok returned spills kept
  exact baseStatus handler.links (saved.keep spills)
    (BaseOp.Write.finish layout handler.control.finish.image call returned
      (fun i lo hi => kept i lo (by omega)))

theorem BaseHandler.read
    (code : BaseOp.ReadStream (loadLinked e.text 0) sites.base take)
    (store : BaseOp.DigitsWrite (loadLinked e.text 0) sites.base writer)
    (write : StepWriter e lengths storage writer) (model : ReadEffects effects) :
    BaseBody e (Cells e lengths storage) effects defs sites 0 := by
  intro k pos b args rest st s a z work calls cursor w t q m family _ paid before initial ready
  obtain ⟨width, tail, u, fuel, rfl, size, active, zero, _, field, hit⟩ := ready
  have empty : tail = [] := List.length_eq_zero_iff.mp size
  subst tail
  have entry := handler.ctrl.entry
  obtain ⟨mapped, above, _, apart⟩ := initial.readerSpace entry handler.space
  have := initial.active.stack.top
  have input := BaseOp.readRAM.tail (pos := 16) initial.input (by omega) (by omega)
  obtain ⟨_, spills, current⟩ := initial.readState entry handler.space handler.arena
    handler.origin before paid (fun i outside rd =>
      BaseOp.readRAM.keep (pos := 16) i (by omega) rd) input
  rw [model.run _ _ _ _ (dispatchState st) family paid.data.2.clean]
  exact handler.readStream code store write current (initial.caller.keep spills) initial.abi
    mapped active zero field hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
