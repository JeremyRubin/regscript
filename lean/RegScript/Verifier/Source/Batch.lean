import RegScript.CSourceFrontend
import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Batch

namespace RegScript.RestrictedC.Verifier.Batch

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def importedCallDequeRoutine := cTree! "verify.c" "call_deque_routine" ["-D_FORTIFY_SOURCE=0"]

theorem call_deque_routine_source : importedCallDequeRoutine = callDequeRoutine.tree false := rfl

def importedArgument := cTree! "verify.c" "batch_argument" ["-D_FORTIFY_SOURCE=0"]

theorem batch_argument_source : importedArgument = batchRules.argument.tree false := rfl

def importedVisit := cTree! "verify.c" "rs_batch_visit" ["-D_FORTIFY_SOURCE=0"]

theorem batch_visit_source : importedVisit = batchRules.visit.tree false := rfl

theorem page_read_source :
    cTree! "pages.c" "rs_page_read" ["-D_FORTIFY_SOURCE=0"] = pageRead.tree false := rfl

theorem scan_decoded_source :
    cTree! "pages.c" "rs_scan_decoded" ["-D_FORTIFY_SOURCE=0"] = scanDecoded.tree false := rfl

def importedFrame := cTree! "verify.c" "run_deque_main" ["-D_FORTIFY_SOURCE=0"]

theorem run_deque_main_source : importedFrame = batchRules.frame.tree false := rfl

def importedScanDequeRoutine := cTree! "verify.c" "scan_deque_routine" ["-D_FORTIFY_SOURCE=0"]

theorem scan_deque_routine_source : importedScanDequeRoutine = scanDequeRoutine.tree false := rfl

def importedLayout := cTree! "verify.c" "deque_layout" ["-D_FORTIFY_SOURCE=0"]
def arenaBytes : Nat := cEnumValue! "RS_DEQUE_BYTES"
def valueBytes : Nat := cEnumValue! "RS_VALUE_BYTES"
def arrayFlag : Nat := cEnumValue! "RS_ARRAY_FLAG"

theorem deque_layout_source :
    importedLayout = directory.layout.tree false := rfl

def importedRanges := cTree! "verify.c" "rs_directory_ranges" ["-D_FORTIFY_SOURCE=0"]
def maxRoutines : Nat := cEnumValue! "MAX_ROUTINES"

theorem rs_directory_ranges_source :
    importedRanges = directory.ranges.tree false := rfl

def importedRun := cTree! "verify.c" "run_deque_program" ["-D_FORTIFY_SOURCE=0"]

theorem run_deque_program_source : importedRun = runDequeProgram.tree false := rfl

end RegScript.RestrictedC.Verifier.Batch
