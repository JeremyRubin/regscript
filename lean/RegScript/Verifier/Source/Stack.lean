import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Stack

namespace RegScript.RestrictedC.Verifier.Stack

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem alloc_cell_source :
    cTree! "memory.c" "alloc_cell" ["-D_FORTIFY_SOURCE=0"] =
      allocCell.tree false := rfl

theorem release_cell_source :
    cTree! "memory.c" "release_cell" ["-D_FORTIFY_SOURCE=0"] =
      releaseCell.tree false := rfl

theorem rs_alt_push_source :
    cTree! "memory.c" "rs_alt_push" ["-D_FORTIFY_SOURCE=0"] =
      rsAltPush.tree false := rfl

theorem rs_alt_pop_source :
    cTree! "memory.c" "rs_alt_pop" ["-D_FORTIFY_SOURCE=0"] =
      rsAltPop.tree false := rfl

theorem rs_stack_at_source :
    cTree! "memory.c" "rs_stack_at" ["-D_FORTIFY_SOURCE=0"] =
      rsStackAt.tree false := rfl

def importedCursor := cTree! "memory.c" "rs_cursor" ["-D_FORTIFY_SOURCE=0"]

theorem rs_cursor_source : importedCursor = rsCursor.tree false := rfl

end RegScript.RestrictedC.Verifier.Stack
