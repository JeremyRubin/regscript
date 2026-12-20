import RegScript.BankSource
import RegScript.CSource.Bank.Decode

namespace RegScript.CSource.DeclaredBankOps
open RestrictedC (bankOpProgram BankOpProgram)

theorem recovered : Decode.read importedAge importedOp = some bankOpProgram := by
  obtain ⟨size32,op⟩ := op_tree
  rw [age_tree, op, Decode.round_trip]

def program : BankOpProgram :=
  (Decode.read importedAge importedOp).get (by rw [recovered]; rfl)

theorem program_eq : program = bankOpProgram :=
  Option.some.inj ((Option.some_get _).trans recovered)

/-- The actual input to the evaluator also accounts for every fixed
operand and statement left implicit by the field reader. -/
theorem recovered_trees : importedAge = program.ageTree ∧ ∃ size32, importedOp = program.opTree size32 :=
  Decode.sound (Option.some_get _).symm

end RegScript.CSource.DeclaredBankOps
