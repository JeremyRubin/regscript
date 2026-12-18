import RegScript.VerifierTrees
import RegScript.HashPrograms

namespace RegScript.RestrictedC.Verifier.Hash

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem total_length_source :
    cTree! "hash.c" "total_length" ["-D_FORTIFY_SOURCE=0"] =
      totalLength.tree false := rfl

theorem digest_source :
    cTree! "hash.c" "digest" ["-D_FORTIFY_SOURCE=0"] =
      digest.tree false := rfl

theorem hash_vector_source :
    cTree! "hash.c" "hash_vector" ["-D_FORTIFY_SOURCE=0"] =
      hashVector.tree false := rfl

theorem read_integer_source :
    cTree! "hash.c" "read_integer" ["-D_FORTIFY_SOURCE=0"] =
      readInteger.tree false := rfl

theorem put_be_source :
    cTree! "hash.c" "put_be" ["-D_FORTIFY_SOURCE=0"] =
      putBe.tree false := rfl

theorem digest_chain_source :
    cTree! "hash.c" "digest_chain" ["-D_FORTIFY_SOURCE=0"] =
      digestChain.tree false := rfl

theorem chain_source :
    cTree! "hash.c" "chain" ["-D_FORTIFY_SOURCE=0"] =
      chain.tree false := rfl

theorem path_source :
    ∃ abi, cTree! "hash.c" "path" ["-D_FORTIFY_SOURCE=0"] =
      path.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem rs_hash_op_source :
    cTree! "hash.c" "rs_hash_op" ["-D_FORTIFY_SOURCE=0"] =
      rsHashOp.tree false := rfl

theorem rs_policy_hash_source :
    cTree! "hash.c" "rs_policy_hash" ["-D_FORTIFY_SOURCE=0"] =
      rsPolicyHash.tree false := rfl

end RegScript.RestrictedC.Verifier.Hash
