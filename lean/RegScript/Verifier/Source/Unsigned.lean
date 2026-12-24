import RegScript.CSource.Clang.Declarations
import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Policy

namespace RegScript.RestrictedC.Verifier.Policy

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def importedReadUnsigned := cTree! "policy.c" "read_unsigned" ["-D_FORTIFY_SOURCE=0"]

theorem read_unsigned_source :
    importedReadUnsigned = readUnsigned.tree false := rfl

def importedEncodeUnsigned := cTree! "policy.c" "encode_unsigned" ["-D_FORTIFY_SOURCE=0"]

theorem encode_unsigned_source :
    importedEncodeUnsigned = encodeUnsigned.tree false := rfl

end RegScript.RestrictedC.Verifier.Policy
