import RegScript.CSource.Clang.Table
import RegScript.Verifier.Imports

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace RegScript.CSource.Clang.Release

check_clang_table batch 10 as batch_read

end RegScript.CSource.Clang.Release
