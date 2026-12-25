import WalkExecAllSegmentCall
import WalkExecAllSegmentCursor
import ExecSegmentCount

/-! Read the selector count once. The tail call preserves the return
  address and opens the segment frame below the base handler. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t r u v : Registers}
  {a z m : RAM} {lengths storage slots pos cursor start fuel : Nat}
  {b count : UInt8} {work : Work} {calls : UInt32} {tags rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}

/-- The base frame ends 80 bytes below the walker. The segment frame
    takes another 112 bytes below the 1648-byte base frame. -/
private theorem segmentStack {depth pc : Nat}
    (top : v 2+1728 = e.v 2) (room : depth+64 ≤ e.v 2)
    (mapped : Mapped e.domain (depth+64-256) (e.v 2-(depth+64)))
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (deep : 1840 ≤ depth) :
    SegmentOp.Stack e.domain v pc ∧
    ∀ j, j < e.v 2-depth ∨ e.v 2 ≤ j → SegmentOp.saved v a j = a j := by
  have space : 112 ≤ v 2 := by omega
  refine ⟨⟨fits, link, space, ?_⟩, ?_⟩
  · intro j lo hi
    unfold SegmentOp.base at lo hi
    exact mapped j (by omega) (by omega)
  intro j away
  exact SegmentOp.saved.keep space (by unfold SegmentOp.base; omega)

private theorem segmentSaved {len : Nat}
    (top : v 2+1728 = e.v 2) (room : 112 ≤ v 2) (rd : u 11 = e.v 2+10088) :
    SegmentSaved e v (SegmentOp.saved v
      (OperandReader.advance (u 11) len (count::(tags++rest)) 1 m)) m := by
  intro j region
  exact (SegmentOp.saved.keep room (by unfold SegmentOp.base; omega)).trans
    (store_outside _ _ _ _ _ (by omega))

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

private theorem dispatched
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ((count::tags)++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b (count::tags) rest s w t r m
      (Batch.unitCost work) (calls+1)) :
    WriteState e lengths storage k (pos+1) (count::(tags++rest)) (dispatchState st)
      m (Batch.unitCost work) (calls+1) cursor := by
  have read : ReadStep e.v m a := fun j area rd fee => before j (by omega) rd fee
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have state := initial.state
  rw [← free] at state
  have ready := paid.writeState (args := []) (rest := count::(tags++rest))
    handler.ctrl.entry handler.space handler.arena (Nat.zero_le _) read state
  rw [free] at ready
  exact ready

theorem BaseHandler.segmentEnter
    (layout : SegmentOp.Layout (loadLinked e.text 0) start)
    (code : SegmentOp.CountCode (loadLinked e.text 0) sites.segments start)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ((count::tags)++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b (count::tags) rest s w t r m
      (Batch.unitCost work) (calls+1))
    (invoke : BaseInvoke e.domain t u (e.start+356) (sites.base+83) (t 11) m)
    (dest : u 13 = BaseOp.base t+1568)
    (hit : Link.AtPC e.text e.domain s fuel sites.segments u m) :
    ∃ v h n, Preserved u v ∧ v 14 = count.toNat ∧ SegmentCall e v t ∧
      SegmentState e v lengths storage k (pos+1+1) (tags++rest) (dispatchState st)
        h m (Batch.unitCost work) (calls+1) cursor [] ∧
      SegmentOp.Frame e.domain v (put v 2 (SegmentOp.base v)) (sites.base+83) h ∧
      Link.AtPC e.text e.domain s n (start+14) (put v 2 (SegmentOp.base v)) h := by
  have ready := dispatched handler paid before initial
  have rd := invoke.input.trans initial.abi.reader
  obtain ⟨header, wire, input⟩ := ready.segmentRead handler.ctrl.entry rd
  obtain ⟨v, held, fits, link, machine, readerEq, buffer, countPtr, size, entered⟩ :=
    code.enter (invoke.fits hit) handler.move.image hit header wire input
  have sp := (held 2 rfl).trans invoke.sp
  have top : v 2+1728 = e.v 2 := by
    rw [sp, ← initial.abi.sp, ← invoke.stack.top]
  have call : SegmentCall e v t := by
    have buf := buffer.trans invoke.buffer
    refine ⟨⟨machine.trans (invoke.state.trans initial.abi.machine), readerEq.trans rd,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, sp, buf, countPtr.trans dest⟩
    have := countPtr.trans dest
    all_goals try unfold SegmentOp.base
    all_goals omega
  have advanced := ready.segmentAdvance handler rd
  obtain ⟨stack, same⟩ := segmentStack (depth := writerDepth) (v := v)
    (a := OperandReader.advance (u 11) (pos+1+(count::(tags++rest)).length) (count::(tags++rest)) 1 m)
    top handler.space.room handler.space.mapped fits (link.trans invoke.link) (by decide)
  obtain ⟨step, frame⟩ := layout.enter handler.move.image entered stack
  have current := advanced.scratch handler.ctrl.entry handler.space handler.arena handler.origin same
  exact ⟨v, _, _, held, size, call, ⟨current, segmentSaved top stack.room rd, by decide,
    SegmentOp.Descriptors.nil⟩, frame, step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
