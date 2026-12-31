import WalkExecAllSegmentCall
import WalkExecAllSegmentCursor
import ExecSegmentCount

/-! Enter each segment frame with the incoming ABI registers. The
  descriptor invariant uses the normalized argument order. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t r u v : Registers}
  {a z m : RAM} {lengths storage slots pos cursor start fuel : Nat}
  {b count : UInt8} {work : Work} {calls : UInt32} {tags rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.segmentFrame {pc : Nat} {form : SegmentOp.Form}
    (layout : SegmentOp.Push (loadLinked e.text 0) start form)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (args : SegmentArgs e u) (top : v 2+288 ≤ e.v 2)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (sp : v 2 = u 2)
    (hit : Link.AtPC e.text e.domain s fuel start v m) :
    let h := SegmentOp.saved form v m
    SegmentState e u lengths storage k pos rest st h m work calls cursor [] ∧
    SegmentOp.Frame form e.domain v (put v 2 (form.base v)) pc h ∧
    Link.AtPC e.text e.domain s (fuel+(form.slots.length+1)) (start+(form.slots.length+1))
      (put v 2 (form.base v)) h := by
  have := handler.space.room
  have below := args.stack
  unfold SegmentOp.bottom at below
  have := args.floor
  have stack : SegmentOp.Stack e.domain v pc :=
    ⟨fits, link, by omega, fun j lo hi => handler.segmentMapped j
      (by omega) (by omega)⟩
  have same (i : Nat) (outside : i < e.v 2-writerDepth ∨ v 2 ≤ i) :
      SegmentOp.saved form v m i = m i :=
    SegmentOp.saved.keep (by omega) (by unfold SegmentOp.bottom; omega)
  obtain ⟨step, frame⟩ := layout.enter handler.move.image hit stack
  have current := ready.scratch handler.ctrl.entry handler.space handler.arena handler.origin
    (z := SegmentOp.saved form v m) (fun i away => same i (by omega))
  exact ⟨⟨current, fun j r => same j (by omega),
    by decide, SegmentOp.Descriptors.nil⟩, frame, step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
