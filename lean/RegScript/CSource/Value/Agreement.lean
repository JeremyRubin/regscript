import RegScript.CSource.Dispatch.Agreement
import RegScript.CSource.Value.SighashRecovery
import RegScript.CSource.Value.Slice
import RegScript.CSource.Value.Digits
import RegScript.CSource.Value.Read
import RegScript.CSource.Value.Write
import RegScript.CSource.Value.JoinBits
import RegScript.CSource.Value.Join
import RegScript.CSource.Value.Sum
import RegScript.CSource.Value.Compare

namespace RegScript.CSource
open RestrictedC.Verifier Clang ValueOperand

set_option maxRecDepth 16384

private theorem included : Release.value ⊆ Release.imports := by
  intro x here
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ here))

theorem ValueField.release_iff (tree : Tree) :
    ValueField.decode tree = some ValueField.rules ↔ Clang.read tree = Dispatch.lookup "field" := by
  apply Dispatch.agree included ⟨0,by decide⟩
  · exact (Option.some_get ValueField.decoded).symm
  · rfl

theorem ValueSlice.release_iff (tree : Tree) :
    ValueSlice.decode tree = some ValueSlice.rules ↔ Clang.read tree = Dispatch.lookup "slice" := by
  apply Dispatch.agree included ⟨1,by decide⟩
  · exact (Option.some_get ValueSlice.decoded).symm
  · rfl

theorem ValueDigits.release_iff (tree : Tree) :
    ValueDigits.decode tree = some ValueDigits.rules ↔ Clang.read tree = Dispatch.lookup "digits" := by
  apply Dispatch.agree included ⟨2,by decide⟩
  · exact (Option.some_get ValueDigits.decoded).symm
  · rfl

theorem WordWrite.release_iff (tree : Tree) :
    WordWrite.checked tree = some WordWrite.writer ↔ Clang.read tree = Dispatch.lookup "write_uint" := by
  apply Dispatch.agree included ⟨3,by decide⟩
  · exact (Option.some_get WordWrite.checked_ok).symm
  · rfl

theorem WordRead.release_iff (tree : Tree) :
    WordRead.direct tree = some WordRead.value ↔ Clang.read tree = Dispatch.lookup "read_uint" := by
  apply Dispatch.agree included ⟨4,by decide⟩
  · exact (Option.some_get WordRead.direct_ok).symm
  · rfl

/-- The specialized reader must also recover the ABI of this build. -/
theorem ValueJoin.release_iff (tree : Tree) :
    ValueJoin.decode tree = some (Release.layout.val,ValueJoin.rules) ↔
      Clang.read tree = Dispatch.lookup "join_bits" := by
  rw [ValueJoin.decode_iff,ValueJoin.emitted]
  · exact Dispatch.selected included ⟨5,by decide⟩ tree rfl
  all_goals rw [ValueJoin.fields]; rfl

theorem ValueConcat.release_iff (tree : Tree) :
    ValueConcat.decode tree = some ValueConcat.rules ↔ Clang.read tree = Dispatch.lookup "join" := by
  apply Dispatch.agree included ⟨6,by decide⟩
  · exact (Option.some_get ValueConcat.decoded).symm
  · rfl

theorem ValueSum.release_iff (tree : Tree) :
    ValueSum.decode tree = some ValueSum.program ↔ Clang.read tree = Dispatch.lookup "sum_abs" := by
  apply Dispatch.agree included ⟨7,by decide⟩
  · exact (Option.some_get ValueSum.decoded).symm
  · rfl

theorem VerifyEqual.release_iff (tree : Tree) :
    VerifyEqual.decode tree = some VerifyEqual.program ↔ Clang.read tree = Dispatch.lookup "verify_equal" := by
  apply Dispatch.agree included ⟨8,by decide⟩
  · exact (Option.some_get VerifyEqual.decoded).symm
  · rfl

theorem Sighash.release_iff (tree : Tree) :
    Sighash.decode tree = some Sighash.program ↔ Clang.read tree = Dispatch.lookup "sighash" := by
  apply Dispatch.agree included ⟨9,by decide⟩
  · exact (Option.some_get Sighash.decoded).symm
  · rfl

theorem BaseExec.release_iff (tree : Tree) :
    tree = Value.rsBaseOp.tree false ↔ Clang.read tree = Dispatch.lookup "rs_base_op" :=
  Dispatch.selected included ⟨10,by decide⟩ tree rfl

end RegScript.CSource
