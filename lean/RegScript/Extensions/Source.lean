import RegScript.Verifier.Source.PackedWalk
import RegScript.Verifier.Programs.Extensions

/-! Check the extended walk independently of the base walk. This checks
the calls and their guard conditions at the generated C boundary. -/
namespace RegScript.RestrictedC.Verifier.Extended

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem primary_source :
    cTree! "verify.c" "packed_instruction" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      (primary.apply Walk.packedInstruction).tree false := rfl

theorem policy_source :
    cTree! "verify.c" "packed_policy" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      (policy.apply Walk.packedPolicy).tree false := rfl

theorem constant_source :
    cTree! "verify.c" "packed_constant" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      (constant.apply Walk.packedConstant).tree false := rfl

end RegScript.RestrictedC.Verifier.Extended
