import RegScript.RV64
import RegScript.RVLeaves
import RegScript.ChargePrograms

namespace RegScript.RVCharge
open RV64

set_option maxRecDepth 4096

private theorem units_exec (m : Alu) (r : Registers) :
    run m (load unitsBytes 0) 4 0 r =
      .ret (m.divide (m.plus (m.plus (r 10) (r 11)) (2^64-1)) (r 11)) := by rfl

/-- Any positive divisor, including the byte and padded-block prices. -/
theorem call_units (r : Registers) {n width : Nat} (positive : 0 < width)
    (fits : n + width < 2^64) :
    (call unitsBytes 4 n width r).matches [] (RestrictedC.unitsProgram.eval n width) := by
  rw [call, units_exec, RestrictedC.units_eval]
  change divu (add (add n width) (2^64-1)) width = _
  rw [divu, if_neg (by omega), add, add, Nat.mod_eq_of_lt fits]
  apply congrArg (· / width)
  omega

end RegScript.RVCharge
