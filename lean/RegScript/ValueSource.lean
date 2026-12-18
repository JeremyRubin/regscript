import RegScript.VerifierTrees
import RegScript.ValuePrograms

namespace RegScript.RestrictedC.Verifier.Value

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem field_source :
    cTree! "values.c" "field" ["-D_FORTIFY_SOURCE=0"] =
      field.tree false := rfl

theorem slice_source :
    cTree! "values.c" "slice" ["-D_FORTIFY_SOURCE=0"] =
      slice.tree false := rfl

theorem digits_source :
    cTree! "values.c" "digits" ["-D_FORTIFY_SOURCE=0"] =
      digits.tree false := rfl

theorem write_uint_source :
    cTree! "values.c" "write_uint" ["-D_FORTIFY_SOURCE=0"] =
      writeUint.tree false := rfl

theorem read_uint_source :
    cTree! "values.c" "read_uint" ["-D_FORTIFY_SOURCE=0"] =
      readUint.tree false := rfl

theorem join_bits_source :
    ∃ abi, cTree! "values.c" "join_bits" ["-D_FORTIFY_SOURCE=0"] =
      joinBits.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem join_source :
    cTree! "values.c" "join" ["-D_FORTIFY_SOURCE=0"] =
      join.tree false := rfl

theorem sum_abs_source :
    cTree! "values.c" "sum_abs" ["-D_FORTIFY_SOURCE=0"] =
      sumAbs.tree false := rfl

theorem verify_equal_source :
    cTree! "values.c" "verify_equal" ["-D_FORTIFY_SOURCE=0"] =
      verifyEqual.tree false := rfl

theorem sighash_source :
    cTree! "values.c" "sighash" ["-D_FORTIFY_SOURCE=0"] =
      sighash.tree false := rfl

theorem rs_base_op_source :
    cTree! "values.c" "rs_base_op" ["-D_FORTIFY_SOURCE=0"] =
      rsBaseOp.tree false := rfl

end RegScript.RestrictedC.Verifier.Value
