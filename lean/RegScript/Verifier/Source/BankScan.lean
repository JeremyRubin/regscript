import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Walk

namespace RegScript.RestrictedC.Verifier.Walk

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def importedScanDequeOp := cTree! "verify.c" "scan_deque_op" ["-D_FORTIFY_SOURCE=0"]

theorem scan_deque_op_source : importedScanDequeOp = scanDequeOp.tree false := rfl

end RegScript.RestrictedC.Verifier.Walk
