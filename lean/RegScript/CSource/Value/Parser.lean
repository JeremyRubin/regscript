import RegScript.CSource.Clang.Table
import RegScript.Verifier.Recovery

namespace RegScript.CSource.Clang.Release

-- Reducing one function at a time keeps the parser's intermediate
-- strings local to a single declaration.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

check_clang_table value 11 as value_read

end RegScript.CSource.Clang.Release
