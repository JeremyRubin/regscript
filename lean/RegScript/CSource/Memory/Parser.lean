import RegScript.CSource.Clang.Table
import RegScript.Verifier.Helpers
import RegScript.Verifier.Recovery

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace RegScript.CSource.Clang.Helpers

check_clang_table memory 14 as memory_read
check_clang_table banks 11 as banks_read

end RegScript.CSource.Clang.Helpers

namespace RegScript.CSource.Clang.Release

check_clang_table stack 5 as stack_read

end RegScript.CSource.Clang.Release
