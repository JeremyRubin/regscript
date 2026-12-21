import RegScript.CSource.Dispatch.Agreement
import RegScript.CSource.Hash.Chain
import RegScript.CSource.Hash.Path
import RegScript.CSource.Hash.Policy
import RegScript.CSource.Hash.Vector
import RegScript.CSource.Hash.Rounds
import RegScript.CSource.Value.Read
import RegScript.CSource.Value.Write

namespace RegScript.CSource
open RestrictedC.Verifier Clang ValueOperand

set_option maxRecDepth 16384

private theorem included : Release.hash ⊆ Release.imports := by
  intro x here
  exact List.mem_append_right _ here

theorem HashVector.total_release_iff (tree : Tree) :
    HashVector.total tree = some HashVector.seed ↔ Clang.read tree = Dispatch.lookup "total_length" := by
  apply Dispatch.agree included ⟨0,by decide⟩
  · exact (Option.some_get HashVector.total_ok).symm
  · rfl

theorem Digest.release_iff (tree : Tree) :
    tree = Hash.digest.tree false ↔ Clang.read tree = Dispatch.lookup "digest" :=
  Dispatch.selected included ⟨1,by decide⟩ tree rfl

theorem HashVector.release_iff (tree : Tree) :
    HashVector.decode tree = some HashVector.rules ↔ Clang.read tree = Dispatch.lookup "hash_vector" := by
  apply Dispatch.agree included ⟨2,by decide⟩
  · exact (Option.some_get HashVector.decoded).symm
  · rfl

theorem WordRead.integer_release_iff (tree : Tree) :
    WordRead.checked tree = some WordRead.integer ↔ Clang.read tree = Dispatch.lookup "read_integer" := by
  apply Dispatch.agree included ⟨3,by decide⟩
  · exact (Option.some_get WordRead.checked_ok).symm
  · rfl

theorem WordWrite.address_release_iff (tree : Tree) :
    WordWrite.address tree = some WordWrite.addressShift ↔ Clang.read tree = Dispatch.lookup "put_be" := by
  apply Dispatch.agree included ⟨4,by decide⟩
  · exact (Option.some_get WordWrite.address_ok).symm
  · rfl

theorem ChainRound.release_iff (tree : Tree) :
    ChainRound.decode tree = some ChainRound.rules ↔ Clang.read tree = Dispatch.lookup "digest_chain" := by
  apply Dispatch.agree included ⟨5,by decide⟩
  · exact (Option.some_get ChainRound.decoded).symm
  · rfl

theorem HashChain.release_iff (tree : Tree) :
    HashChain.decode tree = some HashChain.rules ↔ Clang.read tree = Dispatch.lookup "chain" := by
  apply Dispatch.agree included ⟨6,by decide⟩
  · exact (Option.some_get HashChain.decoded).symm
  · rfl

theorem HashPath.release_iff (tree : Tree) :
    HashPath.decode tree = some (Release.layout.val,HashPath.rules) ↔
      Clang.read tree = Dispatch.lookup "path" := by
  rw [HashPath.decode_iff]
  exact Dispatch.selected included ⟨7,by decide⟩ tree rfl

theorem HashExec.release_iff (tree : Tree) :
    tree = Hash.rsHashOp.tree false ↔ Clang.read tree = Dispatch.lookup "rs_hash_op" :=
  Dispatch.selected included ⟨8,by decide⟩ tree rfl

theorem PolicyHash.release_iff (tree : Tree) :
    PolicyHash.decode tree = some PolicyHash.rules ↔ Clang.read tree = Dispatch.lookup "rs_policy_hash" := by
  apply Dispatch.agree included ⟨9,by decide⟩
  · exact (Option.some_get PolicyHash.decoded).symm
  · rfl

end RegScript.CSource
