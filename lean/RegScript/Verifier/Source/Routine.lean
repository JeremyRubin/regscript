import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Routine

namespace RegScript.RestrictedC.Verifier.Routine

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem scan_routine_source :
    cTree! "verify.c" "scan_routine" ["-D_FORTIFY_SOURCE=0"] =
      scanRoutine.tree false := rfl

theorem append_result_source :
    cTree! "verify.c" "append_result" ["-D_FORTIFY_SOURCE=0"] =
      appendResult.tree false := rfl

theorem earlier_result_source :
    cTree! "verify.c" "earlier_result" ["-D_FORTIFY_SOURCE=0"] =
      earlierResult.tree false := rfl

theorem invoke_routine_source :
    cTree! "verify.c" "invoke_routine" ["-D_FORTIFY_SOURCE=0"] =
      invokeRoutine.tree false := rfl

theorem run_schedule_source :
    cTree! "verify.c" "run_schedule" ["-D_FORTIFY_SOURCE=0"] =
      runSchedule.tree false := rfl

theorem run_routines_source :
    cTree! "verify.c" "run_routines" ["-D_FORTIFY_SOURCE=0"] =
      runRoutines.tree false := rfl

end RegScript.RestrictedC.Verifier.Routine
