import RegScript.CSourceFrontend
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.DequeHeader

def source := cTree! "verify.c" "rs_directory_header" ["-D_FORTIFY_SOURCE=0"]
def banks : Nat := cEnumValue! "RS_DEQUE_BANKS"
def limit : Nat := cEnumValue! "RS_BLOCK_COMPUTE_LIMIT"

set_option maxRecDepth 8192 in
theorem source_eq : source = RestrictedC.Verifier.Walk.rsDirectoryHeader.tree false :=
  RestrictedC.Verifier.Walk.rs_directory_header_source

end RegScript.CSource.DequeHeader
