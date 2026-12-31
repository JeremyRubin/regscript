import RegScript.Verifier.Source.PackedWalk
import RegScript.Verifier.Source.Hash
import RegScript.Verifier.Programs.ExtensionOps

/-! The primary dispatch and CHAIN input path are checked alongside
the other walk and hash handlers in Verifier.Source. -/
namespace RegScript.RestrictedC.Verifier.Extended

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem extension_source :
    cTree! "extensions.c" "rs_extension" ["-D_FORTIFY_SOURCE=0"] =
      ExtensionOps.extension.tree false := rfl

theorem specstr_source :
    cTree! "extensions.c" "rs_initial_state" ["-D_FORTIFY_SOURCE=0"] =
      ExtensionOps.specstr.tree false := rfl

theorem stream_fields_source :
    cTree! "extensions.c" "stream_fields" ["-D_FORTIFY_SOURCE=0"] =
      ExtensionOps.streamFields.tree false := rfl

theorem stream_join_source :
    cTree! "extensions.c" "stream_join" ["-D_FORTIFY_SOURCE=0"] =
      ExtensionOps.streamJoin.tree false := rfl

theorem stream_source :
    cTree! "extensions.c" "stream_sha256" ["-D_FORTIFY_SOURCE=0"] =
      ExtensionOps.stream.tree false := rfl

theorem tapbranch_source :
    cTree! "extensions.c" "tapbranch" ["-D_FORTIFY_SOURCE=0"] =
      ExtensionOps.tapbranch.tree false := rfl

end RegScript.RestrictedC.Verifier.Extended
