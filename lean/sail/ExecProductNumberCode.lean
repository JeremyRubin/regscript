import ExecProductReadCode
import ExecPolicyNumberCode

/-! The packed product has four copies of the same conversion.
  Each reader hands off to the selector load at its eleventh offset. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

def Operand.site (arg : Operand) (product : Nat) : PolicyOp.Number.Site :=
  ⟨product+arg.start+11, product+arg.start+22, product+arg.start+49, product+arg.done,
   product+326, 39, 16, arg.reg⟩

abbrev NumberCode (code : List Insn) (product : Nat) (arg : Operand) :=
  PolicyOp.Number.ReadCode code (arg.site product)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
