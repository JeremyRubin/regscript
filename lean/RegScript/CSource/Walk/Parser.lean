import RegScript.CSource.Clang.Table
import RegScript.Verifier.Helpers
import RegScript.Verifier.Recovery

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace RegScript.CSource.Clang.Helpers

check_clang_table reader 4 as reader_read

end RegScript.CSource.Clang.Helpers

namespace RegScript.CSource.Clang.Release

check_clang_table routine 6 as routine_read
check_clang_table batch 8 as batch_read
check_clang_table walk 19 as walk_read

end RegScript.CSource.Clang.Release
