import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Stack

namespace RegScript.RestrictedC.Verifier.Stack

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def importedCursor := cTree! "memory.c" "rs_cursor" ["-D_FORTIFY_SOURCE=0"]

theorem rs_cursor_source : importedCursor = rsCursor.tree false := rfl

end RegScript.RestrictedC.Verifier.Stack
