import RegScript.Verifier.Source.Unsigned

namespace RegScript.RestrictedC.Verifier.Policy

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Check the descriptor and host call signatures in the translation unit
that issues the calls. The host still supplies the callback results. -/
theorem curve_type : cStruct! "policy.c" "RsCurve" =
    [("id", "int"), ("width", "unsigned int"), ("descriptor", "RsSpan")] := rfl

theorem verifier_type : cStruct! "policy.c" "RsVerifier" =
    [("user", "void *"), ("version", "uint32_t"), ("lock_time", "uint32_t"),
     ("sequence", "uint32_t"), ("authenticate", "_Bool (*)(void *, RsSpan, RsSpan, RsSpan)"),
     ("sighash", "_Bool (*)(void *, uint8_t, uint32_t, uint8_t *)"),
     ("digest", "_Bool (*)(void *, const RsSpan *, size_t, uint8_t *)"),
     ("chain", "_Bool (*)(void *, const RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)"),
     ("domain", "_Bool (*)(void *, RsSpan)"),
     ("schnorr", "_Bool (*)(void *, const RsCurve *, RsSpan, RsSpan, RsSpan, _Bool *)"),
     ("pages", "RsPageReads *"),
     ("transaction", "_Bool (*)(void *, unsigned int, uint64_t, RsSpan *)")] := rfl

def importedScriptNumber := cTree! "policy.c" "script_number" ["-D_FORTIFY_SOURCE=0"]

theorem script_number_source :
    ∃ abi, importedScriptNumber =
      scriptNumber.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

def importedEncodeScriptNumber := cTree! "policy.c" "encode_script_number" ["-D_FORTIFY_SOURCE=0"]

theorem encode_script_number_source :
    ∃ abi, importedEncodeScriptNumber =
      encodeScriptNumber.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem put_bool_source :
    cTree! "policy.c" "put_bool" ["-D_FORTIFY_SOURCE=0"] =
      putBool.tree false := rfl

theorem write_word_source :
    cTree! "policy.c" "write_word" ["-D_FORTIFY_SOURCE=0"] =
      writeWord.tree false := rfl

def importedWordBoundary := cTree! "policy.c" "word_boundary" ["-D_FORTIFY_SOURCE=0"]

theorem word_boundary_source :
    importedWordBoundary =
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

def importedTruth := cTree! "policy.c" "truth" ["-D_FORTIFY_SOURCE=0"]

theorem truth_source :
    importedTruth =
      truth.tree false := rfl

def importedByteop := cTree! "policy.c" "byteop" ["-D_FORTIFY_SOURCE=0"]

theorem byteop_source :
    importedByteop =
      byteop.tree false := rfl

def importedLoadCurve := cTree! "policy.c" "load_curve" ["-D_FORTIFY_SOURCE=0"]

theorem load_curve_source :
    importedLoadCurve =
      loadCurve.tree false := rfl

def importedSchnorr := cTree! "policy.c" "schnorr" ["-D_FORTIFY_SOURCE=0"]

theorem schnorr_source :
    importedSchnorr =
      schnorr.tree false := rfl

def importedTimelock := cTree! "policy.c" "timelock" ["-D_FORTIFY_SOURCE=0"]

theorem timelock_source :
    ∃ abi, importedTimelock =
      timelock.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem rs_policy_op_source :
    ∃ abi, cTree! "policy.c" "rs_policy_op" ["-D_FORTIFY_SOURCE=0"] =
      rsPolicyOp.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem packed_product_source :
    cTree! "policy.c" "rs_packed_product" ["-D_FORTIFY_SOURCE=0"] =
      packedProduct.tree false := rfl

theorem packed_alu_source :
    cTree! "policy.c" "rs_packed_alu" ["-D_FORTIFY_SOURCE=0"] =
      packedAlu.tree false := rfl

theorem accumulate_source :
    cTree! "policy.c" "rs_accumulate" ["-D_FORTIFY_SOURCE=0"] =
      accumulate.tree false := rfl

end RegScript.RestrictedC.Verifier.Policy
