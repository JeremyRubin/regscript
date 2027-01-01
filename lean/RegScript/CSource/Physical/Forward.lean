import RegScript.CSource.Physical.Source

namespace RegScript.CSource.Physical
open VM ReleaseWords ResidentRegisters

variable {ctx : Invocation}

/-- Unary scalar JOIN forwards its input without another debit. -/
def move (ord : Option Nat) (dst : Nat) :
    Action ctx (do
      let v ← ReleaseWords.operand (ReleaseMachine.effects ord)
      ReleaseMachine.write dst v) where
  run m := match h : (operandInput ord).run m with
    | none => none
    | some (x,t) => Machine.forward t dst x ((operandInput ord).live m x t h)
  correct m := by
    change _ = ((ReleaseWords.operand (ReleaseMachine.effects ord) (view m)).bind fun pair =>
      ReleaseMachine.write dst pair.1 pair.2)
    rw [← (operandInput ord).correct m]
    dsimp only
    split
    · rename_i miss
      rw [miss]; rfl
    · rename_i x t got
      conv => rhs; rw [got]
      simp only [Option.map_some, Option.bind_some]
      rw [Machine.forward_eq]
      exact (write dst (t.value x)).correct t

end RegScript.CSource.Physical
