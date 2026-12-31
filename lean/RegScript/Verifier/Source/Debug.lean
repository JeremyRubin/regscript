import RegScript.Verifier.Source.Batch
import RegScript.Verifier.Source.Walk

/-! The playground enables extra callbacks at step boundaries. Check
the preprocessed versions of both affected functions separately. -/
namespace RegScript.RestrictedC.Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem batch_visit_debug_source :
    cTree! "verify.c" "rs_batch_visit" ["-D_FORTIFY_SOURCE=0", "-DRS_STEP_DEBUG"] =
      Batch.batchRules.visit.tree true := rfl

theorem walk_step_debug_source :
    cTree! "verify.c" "rs_walk_step" ["-D_FORTIFY_SOURCE=0", "-DRS_STEP_DEBUG"] =
      Walk.walkStep.tree true := rfl

end RegScript.RestrictedC.Verifier
