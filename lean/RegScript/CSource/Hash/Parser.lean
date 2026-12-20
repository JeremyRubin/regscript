import RegScript.CSource.Clang.Table
import RegScript.Verifier.Recovery
import RegScript.Verifier.Helpers

namespace RegScript.CSource.Clang

-- Bound peak memory by checking the parser one function at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace Helpers

check_clang_table pricing 7 as pricing_read

end Helpers

namespace Release

check_clang_table hash 10 as hash_read

end Release
end RegScript.CSource.Clang
