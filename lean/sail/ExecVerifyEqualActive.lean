import ExecBaseFrame

/-! Two source calls in VERIFY_EQUAL share the machine and reader
  pointers. The destination register is available as scratch space. -/
namespace RegScript.RV64.SailProof.BaseOp

structure EqualActive (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 8 = v 10
  reader : w 18 = v 11

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
