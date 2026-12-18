import RegScript.CSourceFrontend
import RegScript.OperandTrees
import RegScript.MemoryTrees

/-! Checked trees for the declared (nonnull deques) memory path. The C
takes and writes of spans act on named cells or one of the projected live
bank records. All borrowed bytes in a group are captured before its write. -/
namespace RegScript.CSource.MemoryServices

set_option maxRecDepth 4096

theorem source_tree : ∃ size32,
    cTree! "memory.c" "rs_source" [] = RestrictedC.sourceProgram.tree size32 := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

theorem operand_tree : cTree! "memory.c" "rs_operand" [] = RestrictedC.operandProgram.tree := rfl

theorem read_tree : cTree! "memory.c" "deque_read" [] = RestrictedC.dequeReadProgram.tree := rfl

theorem bank_selector_tree :
    cTree! "memory.c" "deque_source" [] = RestrictedC.selectorProgram.tree := rfl

theorem push_tree : cTree! "memory.c" "push" [] = RestrictedC.writeProgram.pushTree := rfl

theorem write_tree :
    cTree! "memory.c" "rs_write_value" [] = RestrictedC.writeProgram.writeTree := rfl

theorem append_tree : ∃ size32,
    cTree! "memory.c" "append_segment" [] = RestrictedC.segmentProgram.appendTree size32 := by
  first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩

theorem segments_tree :
    cTree! "memory.c" "rs_segments" [] = RestrictedC.segmentProgram.loopTree := rfl

end RegScript.CSource.MemoryServices
