import ExecSegmentCode
import VerifierExecSegmentCharge
import VerifierExecSegmentEntry
import VerifierExecSegmentSelect
import VerifierExecSegmentPlural
import VerifierExecSegmentSingle

/-! The linked count and list readers share the append helper and rs_source. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier SegmentOp

theorem segment_code : SegmentCode code 3776 3850 3595 :=
  ⟨counted_prefix, list_entry, counted_enter, list_enter, 3917,
    ⟨counted_layout, counted_charge, counted_select, append_layout, segment_plural, segment_single⟩,
    ⟨list_layout, list_charge, list_select, append_layout, segment_plural, segment_single⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
