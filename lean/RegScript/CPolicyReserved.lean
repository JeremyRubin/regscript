import RegScript.Execute

namespace RegScript.VM

/-- RES1 and RES2 each ignore one operand and pay only the dispatch cost. -/
theorem execReserved_eq_debit (ctx : Context) (frame : ExecFrame) (offset : Nat)
    (kind arg : UInt8) (st : Machine) (valid : kind = 0x1e ∨ kind = 0x1f) :
    execInstr ctx frame (.op offset 0xb0 [kind, arg]) st = st.debit 1 := by
  rcases valid with rfl | rfl <;> cases h : st.debit 1 <;> simp [execInstr, policy, h]

end RegScript.VM
