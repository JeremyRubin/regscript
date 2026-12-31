import RegScript.Verifier.Programs.Hash
import RegScript.Verifier.Source.PackedWalk
import RegScript.Verifier.Programs.Extensions
import RegScript.Verifier.Programs.ExtensionOps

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

theorem extension_source :
    cTree! "extensions.c" "rs_extension" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      ExtensionOps.extension.tree false := rfl

theorem specstr_source :
    cTree! "extensions.c" "rs_initial_state" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      ExtensionOps.specstr.tree false := rfl

theorem stream_fields_source :
    cTree! "extensions.c" "stream_fields" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      ExtensionOps.streamFields.tree false := rfl

theorem stream_join_source :
    cTree! "extensions.c" "stream_join" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      ExtensionOps.streamJoin.tree false := rfl

theorem stream_source :
    cTree! "extensions.c" "stream_sha256" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      ExtensionOps.stream.tree false := rfl

theorem chain_source :
    cTree! "hash.c" "chain" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      (ExtensionOps.extendedChain Hash.chain).tree false := rfl

theorem tapbranch_source :
    cTree! "extensions.c" "tapbranch" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      ExtensionOps.tapbranch.tree false := rfl

end RegScript.RestrictedC.Verifier.Extended
