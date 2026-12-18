import RegScript.VerifierTrees
import RegScript.PolicyPrograms

namespace RegScript.RestrictedC.Verifier.Policy

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem script_number_source :
    ∃ abi, cTree! "policy.c" "script_number" ["-D_FORTIFY_SOURCE=0"] =
      scriptNumber.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem encode_script_number_source :
    ∃ abi, cTree! "policy.c" "encode_script_number" ["-D_FORTIFY_SOURCE=0"] =
      encodeScriptNumber.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem put_bool_source :
    cTree! "policy.c" "put_bool" ["-D_FORTIFY_SOURCE=0"] =
      putBool.tree false := rfl

theorem read_unsigned_source :
    cTree! "policy.c" "read_unsigned" ["-D_FORTIFY_SOURCE=0"] =
      readUnsigned.tree false := rfl

theorem encode_unsigned_source :
    cTree! "policy.c" "encode_unsigned" ["-D_FORTIFY_SOURCE=0"] =
      encodeUnsigned.tree false := rfl

theorem write_word_source :
    cTree! "policy.c" "write_word" ["-D_FORTIFY_SOURCE=0"] =
      writeWord.tree false := rfl

theorem word_boundary_source :
    cTree! "policy.c" "word_boundary" ["-D_FORTIFY_SOURCE=0"] =
      wordBoundary.tree false := rfl

theorem product_high_source :
    cTree! "policy.c" "product_high" ["-D_FORTIFY_SOURCE=0"] =
      productHigh.tree false := rfl

theorem numeric_operand_source :
    cTree! "policy.c" "numeric_operand" ["-D_FORTIFY_SOURCE=0"] =
      numericOperand.tree false := rfl

theorem arithmetic_source :
    ∃ abi, cTree! "policy.c" "arithmetic" ["-D_FORTIFY_SOURCE=0"] =
      arithmetic.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem truth_source :
    cTree! "policy.c" "truth" ["-D_FORTIFY_SOURCE=0"] =
      truth.tree false := rfl

theorem byteop_source :
    cTree! "policy.c" "byteop" ["-D_FORTIFY_SOURCE=0"] =
      byteop.tree false := rfl

theorem load_curve_source :
    cTree! "policy.c" "load_curve" ["-D_FORTIFY_SOURCE=0"] =
      loadCurve.tree false := rfl

theorem schnorr_source :
    cTree! "policy.c" "schnorr" ["-D_FORTIFY_SOURCE=0"] =
      schnorr.tree false := rfl

theorem timelock_source :
    ∃ abi, cTree! "policy.c" "timelock" ["-D_FORTIFY_SOURCE=0"] =
      timelock.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem rs_policy_op_source :
    ∃ abi, cTree! "policy.c" "rs_policy_op" ["-D_FORTIFY_SOURCE=0"] =
      rsPolicyOp.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

end RegScript.RestrictedC.Verifier.Policy
