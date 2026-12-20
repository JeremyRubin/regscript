import RegScript.DequeOpTrees

namespace RegScript.CSource.DeclaredBankOps
open RestrictedC (bankOpProgram BankOpProgram)

set_option maxRecDepth 4096 in
theorem age_tree : cTree! "memory.c" "deque_age" [] = bankOpProgram.ageTree := rfl

set_option maxRecDepth 4096 in
theorem op_tree : ∃ size32, cTree! "memory.c" "rs_deque_op" [] = bankOpProgram.opTree size32 := by
  first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩

end RegScript.CSource.DeclaredBankOps
