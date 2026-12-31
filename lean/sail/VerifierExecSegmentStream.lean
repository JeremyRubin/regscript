import ExecSegmentStreamCode
import VerifierExecSegment

/-! Check the resident branch of rs_stream_segments and bind its call
  to the same append_segment routine as the two shorter readers. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

private theorem streamPush : Push code 3786 .stream := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

private theorem streamEntry : StreamEntry code 3786 := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

private theorem streamExit : Layout code (3786+73) .stream := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

private theorem streamCharge : ChargeCode code (3786+73) .stream := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

private theorem streamSelect : SelectCode code (3786+73) 3705 .stream := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

theorem stream_code : StreamCode code 3786 3383 :=
  ⟨streamPush, streamEntry, 3705,
    ⟨streamExit, streamCharge, streamSelect, append_layout, segment_plural, segment_single⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
