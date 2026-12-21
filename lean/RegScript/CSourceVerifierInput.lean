import RegScript.CSourceFrontend
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.Witness
open RestrictedC.Verifier.Walk

def maxWitness : Nat := cEnumValue! "RS_MAX_WITNESS"
def flatLeaf : Nat := cEnumValue! "RS_FLAT_LEAF_VERSION"
def routineLeaf : Nat := cEnumValue! "RS_ROUTINE_LEAF_VERSION"
def declaredLeaf : Nat := cEnumValue! "RS_REGISTER_LEAF_VERSION"
def ticksPerCU : Nat := cEnumValue! "RS_TICKS_PER_CU"
def blockLimit : Nat := cEnumValue! "RS_BLOCK_COMPUTE_LIMIT"

def source := cTree! "verify.c" "verify_input" ["-D_FORTIFY_SOURCE=0"]

set_option maxRecDepth 8192 in
theorem source_eq : source = verifyInput.tree false := verify_input_source

end RegScript.CSource.Witness
