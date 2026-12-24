import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Value

namespace RegScript.RestrictedC.Verifier.Value

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def importedField := cTree! "values.c" "field" ["-D_FORTIFY_SOURCE=0"]

theorem field_source :
    importedField =
      field.tree false := rfl

def importedSlice := cTree! "values.c" "slice" ["-D_FORTIFY_SOURCE=0"]

theorem slice_source :
    importedSlice =
      slice.tree false := rfl

def importedDigits := cTree! "values.c" "digits" ["-D_FORTIFY_SOURCE=0"]

theorem digits_source :
    importedDigits =
      digits.tree false := rfl

def importedWriteUint := cTree! "values.c" "write_uint" ["-D_FORTIFY_SOURCE=0"]

theorem write_uint_source :
    importedWriteUint =
      writeUint.tree false := rfl

def importedReadUint := cTree! "values.c" "read_uint" ["-D_FORTIFY_SOURCE=0"]

theorem read_uint_source :
    importedReadUint =
      readUint.tree false := rfl

def importedJoinBits := cTree! "values.c" "join_bits" ["-D_FORTIFY_SOURCE=0"]

theorem join_bits_source :
    ∃ abi, importedJoinBits =
      joinBits.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

def importedJoin := cTree! "values.c" "join" ["-D_FORTIFY_SOURCE=0"]

theorem join_source :
    importedJoin =
      join.tree false := rfl

def importedSumAbs := cTree! "values.c" "sum_abs" ["-D_FORTIFY_SOURCE=0"]

theorem sum_abs_source :
    importedSumAbs =
      sumAbs.tree false := rfl

def importedVerifyEqual := cTree! "values.c" "verify_equal" ["-D_FORTIFY_SOURCE=0"]

theorem verify_equal_source :
    importedVerifyEqual =
      verifyEqual.tree false := rfl

def importedSighash := cTree! "values.c" "sighash" ["-D_FORTIFY_SOURCE=0"]

theorem sighash_source :
    importedSighash =
      sighash.tree false := rfl

theorem rs_base_op_source :
    cTree! "values.c" "rs_base_op" ["-D_FORTIFY_SOURCE=0"] =
      rsBaseOp.tree false := rfl

theorem rs_packed_slice_source :
    cTree! "values.c" "rs_packed_slice" ["-D_FORTIFY_SOURCE=0"] =
      rsPackedSlice.tree false := rfl

theorem reduce_bytes_source :
    cTree! "values.c" "reduce_bytes" ["-D_FORTIFY_SOURCE=0"] =
      reduceBytes.tree false := rfl

theorem rs_slice_fields_source :
    cTree! "values.c" "rs_slice_fields" ["-D_FORTIFY_SOURCE=0"] =
      rsSliceFields.tree false := rfl

theorem rs_hash_fields_source :
    cTree! "values.c" "rs_hash_fields" ["-D_FORTIFY_SOURCE=0"] =
      rsHashFields.tree false := rfl

theorem rs_equality_field_source :
    cTree! "values.c" "rs_equality_field" ["-D_FORTIFY_SOURCE=0"] =
      rsEqualityField.tree false := rfl

end RegScript.RestrictedC.Verifier.Value
