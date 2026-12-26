import RegScript.DequeOpTrees
import RegScript.CSource.Clang.Declarations

namespace RegScript.CSource.DeclaredBankOps
open RestrictedC (bankOpProgram)

private def bankFields := [("offset","uint32_t"), ("capacity","uint32_t"),
  ("first","uint32_t"), ("count","uint32_t"), ("width","unsigned int"), ("stride","unsigned int")]

private def routineFields := [("body","RsSpan"), ("repeats","unsigned int"),
  ("conditionals","unsigned int"), ("return_mask","uint16_t"), ("arity","uint8_t")]

private def dequeFields := [("banks","DequeBank[64]"), ("has_arrays","_Bool"),
  ("count","unsigned int"), ("routine_count","unsigned int"), ("bank_bytes","unsigned int"),
  ("cursor_count","unsigned int"), ("default_lengths","uint16_t *"),
  ("ages","uint32_t *"), ("routines","const DequeRoutine *"),
  ("arena","uint8_t *"), ("cursor_banks","uint8_t[255]"), ("call_count","unsigned int"),
  ("frames","ReturnFrame *"), ("shadow","RegisterShadow *"),
  ("preserve","uint16_t"), ("dirty","uint16_t")]

/-- The two translation units share the descriptors populated by the
header pass and subsequently indexed during instruction execution. -/
theorem descriptor_types :
    cStruct! "verify.c" "DequeBank" = bankFields ∧ cStruct! "memory.c" "DequeBank" = bankFields ∧
    cStruct! "verify.c" "DequeRoutine" = routineFields ∧ cStruct! "memory.c" "DequeRoutine" = routineFields ∧
    cStruct! "verify.c" "Deques" = dequeFields ∧ cStruct! "memory.c" "Deques" = dequeFields := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def importedAge := cTree! "memory.c" "deque_age" []
def importedOp := cTree! "memory.c" "rs_deque_op" []

set_option maxRecDepth 4096 in
theorem age_tree : importedAge = bankOpProgram.ageTree := rfl

set_option maxRecDepth 4096 in
theorem op_tree : ∃ size32, importedOp = bankOpProgram.opTree size32 := by
  first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩

end RegScript.CSource.DeclaredBankOps
