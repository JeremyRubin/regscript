import RegScript.CSourceFrontend
import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Hash

namespace RegScript.RestrictedC.Verifier.Hash

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def importedTotalLength := cTree! "hash.c" "total_length" ["-D_FORTIFY_SOURCE=0"]

theorem total_length_source : importedTotalLength = totalLength.tree false := rfl

def importedDigest := cTree! "hash.c" "digest" ["-D_FORTIFY_SOURCE=0"]

theorem digest_source : importedDigest = digest.tree false := rfl

def importedHashVector := cTree! "hash.c" "hash_vector" ["-D_FORTIFY_SOURCE=0"]

theorem hash_vector_source :
    importedHashVector =
      hashVector.tree false := rfl

def importedReadInteger := cTree! "hash.c" "read_integer" ["-D_FORTIFY_SOURCE=0"]

theorem read_integer_source :
    importedReadInteger =
      readInteger.tree false := rfl

def importedPutBe := cTree! "hash.c" "put_be" ["-D_FORTIFY_SOURCE=0"]

theorem put_be_source :
    importedPutBe =
      putBe.tree false := rfl

def importedDigestChain := cTree! "hash.c" "digest_chain" ["-D_FORTIFY_SOURCE=0"]

theorem digest_chain_source :
    importedDigestChain =
      digestChain.tree false := rfl

def importedChain := cTree! "hash.c" "chain" ["-D_FORTIFY_SOURCE=0"]

theorem chain_source :
    importedChain =
      chain.tree false := rfl

def importedPath := cTree! "hash.c" "path" ["-D_FORTIFY_SOURCE=0"]

theorem path_source :
    ∃ abi, importedPath =
      path.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

theorem rs_hash_op_source :
    cTree! "hash.c" "rs_hash_op" ["-D_FORTIFY_SOURCE=0"] =
      rsHashOp.tree false := rfl

def policySelector : String → Option Nat
  | "DeclRefExpr EnumConstantDecl P_RIPEMD160:int" => some (cEnumValue! "P_RIPEMD160")
  | "DeclRefExpr EnumConstantDecl P_SHA1:int" => some (cEnumValue! "P_SHA1")
  | "DeclRefExpr EnumConstantDecl P_HASH256:int" => some (cEnumValue! "P_HASH256")
  | "DeclRefExpr EnumConstantDecl P_HASH160:int" => some (cEnumValue! "P_HASH160")
  | _ => none

def importedRsPolicyHash := cTree! "hash.c" "rs_policy_hash" ["-D_FORTIFY_SOURCE=0"]

theorem rs_policy_hash_source :
    importedRsPolicyHash =
      rsPolicyHash.tree false := rfl

end RegScript.RestrictedC.Verifier.Hash
