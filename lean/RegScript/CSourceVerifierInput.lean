import RegScript.CSourceFrontend
import RegScript.WalkSource

namespace RegScript.CSource.Witness
open RestrictedC.Verifier.Walk

def maxWitness : Nat := cEnumValue! "RS_MAX_WITNESS"

def source := cTree! "verify.c" "verify_input" ["-D_FORTIFY_SOURCE=0"]

set_option maxRecDepth 8192 in
theorem source_eq : source = verifyInput.tree false := verify_input_source

end RegScript.CSource.Witness
