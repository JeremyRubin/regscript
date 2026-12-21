import RegScript.CSourceFrontend
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.DequeHeader

def source := cTree! "verify.c" "read_deque_header" ["-D_FORTIFY_SOURCE=0"]
def banks : Nat := cEnumValue! "RS_DEQUE_BANKS"
def limit : Nat := cEnumValue! "RS_BLOCK_COMPUTE_LIMIT"

set_option maxRecDepth 8192 in
theorem source_eq : source = RestrictedC.Verifier.Walk.readDequeHeader.tree false :=
  RestrictedC.Verifier.Walk.read_deque_header_source

end RegScript.CSource.DequeHeader
