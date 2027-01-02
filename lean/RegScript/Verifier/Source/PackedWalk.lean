import RegScript.Verifier.Source.BankScan

namespace RegScript.RestrictedC.Verifier.Walk

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def importedPackedConstant := cTree! "verify.c" "packed_constant" ["-D_FORTIFY_SOURCE=0"]

theorem packed_constant_source : importedPackedConstant = packedConstant.tree false := rfl

def importedPackedPolicy := cTree! "verify.c" "packed_policy" ["-D_FORTIFY_SOURCE=0"]

theorem packed_policy_source : importedPackedPolicy = packedPolicy.tree false := rfl

def importedPackedUnary := cTree! "verify.c" "packed_unary" ["-D_FORTIFY_SOURCE=0"]

theorem packed_unary_source : importedPackedUnary = packedUnary.tree false := rfl

def importedPackedControl := cTree! "verify.c" "packed_control" ["-D_FORTIFY_SOURCE=0"]

theorem packed_control_source : importedPackedControl = packedControl.tree false := rfl

def importedPackedInstruction := cTree! "verify.c" "packed_instruction" ["-D_FORTIFY_SOURCE=0"]

theorem packed_instruction_source : importedPackedInstruction = packedInstruction.tree false := rfl

def importedWalkHeader := cTree! "verify.c" "walk_header" ["-D_FORTIFY_SOURCE=0"]

theorem walk_header_source : importedWalkHeader = walkHeader.tree false := rfl

end RegScript.RestrictedC.Verifier.Walk
