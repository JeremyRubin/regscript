import WalkExecAllBaseSource
import WalkExtendedReader

/-! The direct and packed extension calls agree on the stack, reader,
  saved registers and the charged state at dispatch. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {b kind : UInt8} {work : Work} {calls : UInt32} {bs args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

structure ExtensionEntry (e : Main) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (bs : Bytes) (b : UInt8) (st : State) (s : Cpu) (a m : RAM)
    (work : Work) (calls : UInt32) (cursor pc : Nat) (w t u : Registers)
    (s4 : Nat := ExtensionOp.base t+3288) : Prop where
  ready : WriteState e lengths storage k pos bs st m work calls cursor
  caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner
  before : ReadStep e.v m a
  machine : t 10 = e.v 10
  reader : t 11 = e.v 2+10088
  dst : t 13 = b.toNat%16
  frame : ExtensionOp.Frame e.domain t u (e.start+154) m
  state : u 8 = t 10
  dest : u 9 = t 13
  table : u 20 = s4
  rd : u 18 = t 11
  execute : u 19 = 0
  hit : ∃ n, Link.AtPC e.text e.domain s n pc u m

theorem BaseHandler.directExtension
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Extended.Reader e.text e.start ext sites.byte take)
    (op : extended b)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b bs
      st s a z work calls cursor w) :
    ∃ t u m, ExtensionEntry e lengths storage k (pos+1) bs b (dispatchState st)
      s a m (Batch.unitCost work) (calls+1) cursor (ext+Extended.destination b) w t u := by
  have step := paid.op
  have entry := handler.ctrl.entry
  obtain ⟨h, input⟩ := step.call.active step.args entry step.state.driver
  rw [Suspended.rest_after paid.before.head] at input
  obtain ⟨_, q, keep, frame, hit⟩ := step.hit
  have loop : b ≠ 0x50 := by rintro rfl; exact (by decide : ¬ extended 0x50) op
  have route : WalkBatch.handler b = 149 := by rw [WalkBatch.handler, if_neg loop, if_pos op]
  rw [route] at hit
  obtain ⟨mode, rd, _, dst, machine, tag⟩ := keep.extensionFields h op
  have first := hit.then_tail code.exit_.image (by decide) (code.common.direct rv q)
  have held : Frame e.domain w (e.site+216) (Extended.directArgs rv q) z :=
    (frame.write 11 _ (by decide)).write 12 _ (by decide)
  have reader : rv.plus (q 12) 0 = w 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have selector : rv.plus (q 15) 0 = b.toNat := by
    rw [tag]; exact Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)
  rw [Extended.lo_eq] at dst
  obtain ⟨n, u, live, out, _, done⟩ := code.select code.route first held h input
    (m := z) (fun _ _ _ => rfl) reader selector dst (by omega) mode (.inl op)
  let t := Extended.callArgs (Extended.directArgs rv q) (w 11) e.start
  have top : t 2+112 = e.v 2 := live.outer.top.trans step.args.sp
  have saved : ∀ i, i < e.v 2-4016 ∨ e.v 2 ≤ i → ExtensionOp.saved t z i = z i :=
    fun i away => ExtensionOp.saved.keep live.inner.stack.room
      (by unfold ExtensionOp.base; omega)
  have read : ReadStep e.v z a := fun i low pos fee => paid.writes i (by omega) pos fee
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have state := step.state
  rw [Scope.afterByte paid.before.head, ← free] at state
  have current := paid.writeState (args := []) (rest := bs)
    entry handler.space handler.arena (Nat.zero_le _) read state
  rw [free] at current
  refine ⟨t, u, _, current.scratch entry handler.space handler.arena handler.origin
      (fun i low => saved i (by omega)), ⟨step.args, step.call,
        step.frame.keepSpills (fun i lo hi => saved i (by omega)), live.outer⟩,
    fun i low p f => (saved i (by omega)).trans (read i low p f), machine.trans step.call.machine,
    reader.trans step.call.reader, dst, live.inner, live.machine, out.trans dst.symm,
    live.table, live.reader.trans reader.symm, live.mode.trans step.call.execute, n, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
