import RegScript.CSource.Clang.Table
import RegScript.Verifier.Recovery

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace RegScript.CSource.Clang.Release

check_clang_table policy 18 as policy_read

end RegScript.CSource.Clang.Release
