import RegScript.CSource.Dispatch.Agreement
import RegScript.CSource.Policy.Boundary
import RegScript.CSource.Policy.Bytes
import RegScript.CSource.Policy.Code
import RegScript.CSource.Policy.Encode
import RegScript.CSource.Policy.Load
import RegScript.CSource.Policy.Number
import RegScript.CSource.Policy.Schnorr
import RegScript.CSource.Policy.Timelock
import RegScript.CSource.Policy.Truth
import RegScript.CSource.Policy.Unsigned

namespace RegScript.CSource
open RestrictedC.Verifier Clang PolicyCode

set_option maxRecDepth 16384

theorem ScriptNumber.release_iff (tree : Tree) :
    ScriptNumber.decode tree = some (Release.layout.val,ScriptNumber.format) ↔
      Clang.read tree = Dispatch.lookup "script_number" := by
  rw [ScriptNumber.decode_iff]
  exact Dispatch.selected included ⟨0,by decide⟩ tree rfl

theorem ScriptEncode.release_iff (tree : Tree) :
    ScriptEncode.decode tree = some (Release.layout.val,ScriptEncode.rules) ↔
      Clang.read tree = Dispatch.lookup "encode_script_number" := by
  rw [ScriptEncode.decode_iff]
  exact Dispatch.selected included ⟨1,by decide⟩ tree rfl

theorem PolicyCode.putBool.release_iff (tree : Tree) :
    tree = Policy.putBool.tree false ↔
      Clang.read tree = Dispatch.lookup "put_bool" :=
  Dispatch.selected included ⟨2,by decide⟩ tree rfl

theorem UnsignedWord.read_release_iff (tree : Tree) :
    UnsignedWord.read tree = some UnsignedWord.reader ↔
      Clang.read tree = Dispatch.lookup "read_unsigned" := by
  apply Dispatch.agree included ⟨3,by decide⟩
  · exact (Option.some_get UnsignedWord.read_ok).symm
  · rfl

theorem UnsignedWord.write_release_iff (tree : Tree) :
    UnsignedWord.write tree = some UnsignedWord.writer ↔
      Clang.read tree = Dispatch.lookup "encode_unsigned" := by
  apply Dispatch.agree included ⟨4,by decide⟩
  · exact (Option.some_get UnsignedWord.write_ok).symm
  · rfl

theorem PolicyCode.writeWord.release_iff (tree : Tree) :
    tree = Policy.writeWord.tree false ↔
      Clang.read tree = Dispatch.lookup "write_word" :=
  Dispatch.selected included ⟨5,by decide⟩ tree rfl

theorem WordBoundary.release_iff (tree : Tree) :
    WordBoundary.decode tree = some WordBoundary.layout ↔
      Clang.read tree = Dispatch.lookup "word_boundary" := by
  apply Dispatch.agree included ⟨6,by decide⟩
  · exact (Option.some_get WordBoundary.decoded).symm
  · rfl

theorem PolicyCode.productHigh.release_iff (tree : Tree) :
    tree = Policy.productHigh.tree false ↔
      Clang.read tree = Dispatch.lookup "product_high" :=
  Dispatch.selected included ⟨7,by decide⟩ tree rfl

theorem PolicyCode.numericOperand.release_iff (tree : Tree) :
    tree = Policy.numericOperand.tree false ↔
      Clang.read tree = Dispatch.lookup "numeric_operand" :=
  Dispatch.selected included ⟨8,by decide⟩ tree rfl

theorem PolicyCode.arithmetic.release_iff (tree : Tree) :
    tree = Policy.arithmetic.tree false Release.layout.val ↔
      Clang.read tree = Dispatch.lookup "arithmetic" :=
  Dispatch.selected included ⟨9,by decide⟩ tree rfl

theorem PolicyTruth.release_iff (tree : Tree) :
    PolicyTruth.decode tree = some PolicyTruth.sign ↔
      Clang.read tree = Dispatch.lookup "truth" := by
  apply Dispatch.agree included ⟨10,by decide⟩
  · exact (Option.some_get PolicyTruth.decoded).symm
  · rfl

theorem PolicyBytes.release_iff (tree : Tree) :
    PolicyBytes.decode tree = some PolicyBytes.rules ↔
      Clang.read tree = Dispatch.lookup "byteop" := by
  apply Dispatch.agree included ⟨11,by decide⟩
  · exact (Option.some_get PolicyBytes.decoded).symm
  · rfl

theorem Curves.load_release_iff (tree : Tree) :
    Curves.decodeLoad tree = some Curves.loading ↔
      Clang.read tree = Dispatch.lookup "load_curve" := by
  apply Dispatch.agree included ⟨12,by decide⟩
  · exact (Option.some_get Curves.load_decoded).symm
  · rfl

theorem Curves.verify_release_iff (tree : Tree) :
    Curves.decodeVerify tree = some Curves.verify ↔
      Clang.read tree = Dispatch.lookup "schnorr" := by
  apply Dispatch.agree included ⟨13,by decide⟩
  · exact (Option.some_get Curves.verify_decoded).symm
  · rfl

theorem PolicyLock.release_iff (tree : Tree) :
    PolicyLock.decode tree = some (Release.layout.val,PolicyLock.format) ↔
      Clang.read tree = Dispatch.lookup "timelock" := by
  rw [PolicyLock.decode_iff]
  exact Dispatch.selected included ⟨14,by decide⟩ tree rfl

theorem ReleaseRoute.release_iff (tree : Tree) :
    tree = Policy.rsPolicyOp.tree false Release.layout.val ↔
      Clang.read tree = Dispatch.lookup "rs_policy_op" :=
  Dispatch.selected included ⟨15,by decide⟩ tree rfl

end RegScript.CSource
