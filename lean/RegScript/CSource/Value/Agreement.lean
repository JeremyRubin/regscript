import RegScript.CSource.Value.Parser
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

/-- Fix a row of the imported unit. Look up its name in the entire
release, so two failed lookups can never count as agreement. -/
private theorem selected (i : Fin Release.value.length) {name : String} (tree : Tree)
    (found : Dispatch.lookup name = some (Release.value.get i).program) :
    tree = (Release.value.get i).source ↔ Clang.read tree = Dispatch.lookup name := by
  have ok := Release.value_read _ (List.get_mem Release.value i)
  rw [found]
  exact ⟨fun eq => eq.symm ▸ ok, fun got => (Clang.sound got).trans (Clang.sound ok).symm⟩

private theorem agree {α : Type} {fields : Tree → Option α} {emit : α → Program}
    {spec : α} {name : String} (i : Fin Release.value.length) (tree : Tree)
    (ok : decodeHandler fields emit (Release.value.get i).source = some spec)
    (found : Dispatch.lookup name = some (Release.value.get i).program) :
    decodeHandler fields emit tree = some spec ↔ Clang.read tree = Dispatch.lookup name :=
  (decode_unique ok).trans (selected i tree found)

theorem ValueField.release_iff (tree : Tree) :
    ValueField.decode tree = some ValueField.rules ↔ Clang.read tree = Dispatch.lookup "field" := by
  apply agree ⟨0,by decide⟩
  · exact (Option.some_get ValueField.decoded).symm
  · rfl

theorem ValueSlice.release_iff (tree : Tree) :
    ValueSlice.decode tree = some ValueSlice.rules ↔ Clang.read tree = Dispatch.lookup "slice" := by
  apply agree ⟨1,by decide⟩
  · exact (Option.some_get ValueSlice.decoded).symm
  · rfl

theorem ValueDigits.release_iff (tree : Tree) :
    ValueDigits.decode tree = some ValueDigits.rules ↔ Clang.read tree = Dispatch.lookup "digits" := by
  apply agree ⟨2,by decide⟩
  · exact (Option.some_get ValueDigits.decoded).symm
  · rfl

theorem WordWrite.release_iff (tree : Tree) :
    WordWrite.checked tree = some WordWrite.writer ↔ Clang.read tree = Dispatch.lookup "write_uint" := by
  apply agree ⟨3,by decide⟩
  · exact (Option.some_get WordWrite.checked_ok).symm
  · rfl

theorem WordRead.release_iff (tree : Tree) :
    WordRead.direct tree = some WordRead.value ↔ Clang.read tree = Dispatch.lookup "read_uint" := by
  apply agree ⟨4,by decide⟩
  · exact (Option.some_get WordRead.direct_ok).symm
  · rfl

/-- The specialized reader must also recover the ABI of this build. -/
theorem ValueJoin.release_iff (tree : Tree) :
    ValueJoin.decode tree = some (Release.layout.val,ValueJoin.rules) ↔
      Clang.read tree = Dispatch.lookup "join_bits" := by
  rw [ValueJoin.decode_iff,ValueJoin.emitted]
  · exact selected ⟨5,by decide⟩ tree rfl
  all_goals rw [ValueJoin.fields]; rfl

theorem ValueConcat.release_iff (tree : Tree) :
    ValueConcat.decode tree = some ValueConcat.rules ↔ Clang.read tree = Dispatch.lookup "join" := by
  apply agree ⟨6,by decide⟩
  · exact (Option.some_get ValueConcat.decoded).symm
  · rfl

theorem ValueSum.release_iff (tree : Tree) :
    ValueSum.decode tree = some ValueSum.program ↔ Clang.read tree = Dispatch.lookup "sum_abs" := by
  apply agree ⟨7,by decide⟩
  · exact (Option.some_get ValueSum.decoded).symm
  · rfl

theorem VerifyEqual.release_iff (tree : Tree) :
    VerifyEqual.decode tree = some VerifyEqual.program ↔ Clang.read tree = Dispatch.lookup "verify_equal" := by
  apply agree ⟨8,by decide⟩
  · exact (Option.some_get VerifyEqual.decoded).symm
  · rfl

theorem BaseExec.release_iff (tree : Tree) :
    tree = Value.rsBaseOp.tree false ↔ Clang.read tree = Dispatch.lookup "rs_base_op" :=
  selected ⟨10,by decide⟩ tree rfl

end RegScript.CSource
