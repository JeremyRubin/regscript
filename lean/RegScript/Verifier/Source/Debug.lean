import RegScript.Verifier.Source.Batch
import RegScript.Verifier.Source.Routine
import RegScript.Verifier.Source.Walk

/-! The playground enables extra callbacks at step boundaries. Check
the preprocessed versions of all four affected functions separately. -/
namespace RegScript.RestrictedC.Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem batch_visit_debug_source :
    cTree! "verify.c" "batch_visit" ["-D_FORTIFY_SOURCE=0", "-DRS_STEP_DEBUG"] =
      Batch.batchRules.visit.tree true := rfl

theorem run_schedule_debug_source :
    cTree! "verify.c" "run_schedule" ["-D_FORTIFY_SOURCE=0", "-DRS_STEP_DEBUG"] =
      Routine.runSchedule.tree true := rfl

theorem run_routines_debug_source :
    cTree! "verify.c" "run_routines" ["-D_FORTIFY_SOURCE=0", "-DRS_STEP_DEBUG"] =
      Routine.runRoutines.tree true := rfl

theorem walk_step_debug_source :
    cTree! "verify.c" "walk_step" ["-D_FORTIFY_SOURCE=0", "-DRS_STEP_DEBUG"] =
      Walk.walkStep.tree true := rfl

end RegScript.RestrictedC.Verifier
