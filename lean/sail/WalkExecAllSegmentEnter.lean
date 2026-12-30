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

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

/-- Both the base and hash handlers call the same segment loop. The
    stack pointer determines which caller bytes have to survive. -/
theorem BaseHandler.segmentFrame {pc : Nat}
    (layout : SegmentOp.Layout (loadLinked e.text 0) start)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (args : SegmentArgs e v) (top : v 2+288 ≤ e.v 2)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (saved : SegmentSaved e v m a)
    (hit : Link.AtPC e.text e.domain s fuel start v m) :
    let h := SegmentOp.saved v m
    SegmentState e v lengths storage k pos rest st h a work calls cursor [] ∧
    SegmentOp.Frame e.domain v (put v 2 (SegmentOp.base v)) pc h ∧
    Link.AtPC e.text e.domain s (fuel+13) (start+13) (put v 2 (SegmentOp.base v)) h := by
  have := handler.space.room
  have below := args.stack
  unfold SegmentOp.base at below
  have stack : SegmentOp.Stack e.domain v pc :=
    ⟨fits, link, by omega, fun j lo hi => handler.space.mapped j
      (by unfold SegmentOp.base at lo; omega) (by unfold SegmentOp.base at hi; omega)⟩
  have same (i : Nat) (outside : i < e.v 2-writerDepth ∨ v 2 ≤ i) :
      SegmentOp.saved v m i = m i :=
    SegmentOp.saved.keep stack.room (by unfold SegmentOp.base; omega)
  obtain ⟨step, frame⟩ := layout.enter handler.move.image hit stack
  have current := ready.scratch handler.ctrl.entry handler.space handler.arena handler.origin
    (z := SegmentOp.saved v m) (fun i away => same i (by omega))
  exact ⟨⟨current, fun j r => (same j (by omega)).trans (saved j r),
    by decide, SegmentOp.Descriptors.nil⟩, frame, step⟩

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
    (invoke : BaseInvoke e.domain t u (e.start+248) (sites.base+112) (t 11) 528 m)
    (dest : u 13 = BaseOp.base t+1560)
    (hit : Link.AtPC e.text e.domain s fuel sites.segments u m) :
    ∃ v h n, Preserved u v ∧ v 14 = count.toNat ∧ SegmentCall e v t ∧
      SegmentState e v lengths storage k (pos+1+1) (tags++rest) (dispatchState st)
        h m (Batch.unitCost work) (calls+1) cursor [] ∧
      SegmentOp.Frame e.domain v (put v 2 (SegmentOp.base v)) (sites.base+112) h ∧
      Link.AtPC e.text e.domain s n (start+13) (put v 2 (SegmentOp.base v)) h := by
  have ready := dispatched handler paid before initial
  have rd := invoke.input.trans initial.abi.reader
  obtain ⟨header, wire, input⟩ := ready.segmentRead handler.ctrl.entry rd
  obtain ⟨v, held, fits, link, machine, readerEq, buffer, countPtr, size, entered⟩ :=
    code.enter (invoke.fits hit) handler.move.image hit header wire input
  have sp := (held 2 rfl).trans invoke.sp
  have top : v 2+1760 = e.v 2 := by
    rw [sp, ← initial.abi.sp, ← invoke.stack.top]
  have call : SegmentCall e v t := by
    have buf := buffer.trans invoke.buffer
    refine ⟨⟨machine.trans (invoke.state.trans initial.abi.machine), readerEq.trans rd,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, sp, buf, countPtr.trans dest⟩
    have := countPtr.trans dest
    all_goals try unfold SegmentOp.base
    all_goals omega
  have advanced := ready.segmentAdvance handler rd
  have kept : SegmentSaved e v
      (OperandReader.advance (u 11) (pos+1+(count::(tags++rest)).length) (count::(tags++rest)) 1 m)
      m := fun j region => store_outside _ _ _ _ _ (by omega)
  obtain ⟨current, frame, step⟩ := handler.segmentFrame layout advanced call.toSegmentArgs
    (by omega) fits (link.trans invoke.link) kept entered
  exact ⟨v, _, _, held, size, call, current, frame, step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
