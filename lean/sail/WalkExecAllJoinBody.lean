import WalkExecAllSegmentEnter
import WalkExecAllSegmentDecode
import WalkExecAllJoinReturn

/-! Discharge JOIN for all scanned operands and initial machine states. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {effects : ReleaseControl.Effects State}

theorem BaseHandler.join
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (segments : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (code : BaseOp.Join.Code (loadLinked e.text 0) sites.base)
    (store : BaseOp.DigitsWrite (loadLinked e.text 0) sites.base writer)
    (write : StepWriter e lengths storage writer) (model : JoinEffects effects) :
    BaseBody e (Cells e lengths storage) effects defs sites 6 := by
  intro k pos b args rest st s a z work calls cursor w t r m family _ paid before initial ready
  obtain ⟨count, tags, rfl, width⟩ := joinFields initial.fields family
  obtain ⟨u, _, invoke, dest, hit⟩ := ready
  obtain ⟨v, h, n, held, size, call, current, frame, entered⟩ :=
    handler.segmentEnter segments.layout segments.count paid before initial invoke dest hit
  have lo : e.v 2-writerDepth ≤ SegmentOp.base v := by
    have := initial.abi.sp
    rw [SegmentOp.base, call.sp, BaseOp.base]
    omega
  have run := handler.segmentDecode segments initial.abi call (size.trans width)
    current frame entered lo
  rw [show pos+1+1+tags.length = pos+1+(count::tags).length by
    rw [List.length_cons]; omega] at run
  rw [model.run _ _ _ _ _ (dispatchState st) family width paid.data.2.clean]
  exact handler.joinReturn code store write initial invoke held call run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
