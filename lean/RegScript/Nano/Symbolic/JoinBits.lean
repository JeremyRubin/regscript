import RegScript.Nano.Symbolic.Operands
import RegScript.Nano.Symbolic.Join

namespace RegScript.NanoBase.Symbolic.Join
open Std.Tactic.BVDecide ShaMessage Frame

def execute (os : List Nat) (dst : Nat) : Handler :=
  operand os fun high =>
  operand os fun low =>
  nextByte fun shift =>
  nextByte fun width =>
  put dst (compile high low shift.toNat width.toNat)

theorem execute_eq (os : List Nat) (dst : Nat) (env : BVExpr.Assignment) (ctx : VM.Context) :
    Correct env ctx (execute os dst) (do
      let high ← ReleaseWords.operand (ReleaseMachine.effects os.head?)
      let low ← ReleaseWords.operand (ReleaseMachine.effects os.head?)
      let shift ← ReleaseMachine.codeByte
      let width ← ReleaseMachine.codeByte
      let result ← liftM (show Option Bytes from do
        guard (high.length ≤ 8 ∧ low.length ≤ 8)
        CSource.ReleaseFieldOps.joinedSpec high low shift.toNat width.toNat)
      ReleaseMachine.write dst result) := by
  unfold execute
  refine operand_eq os fun high => operand_eq os fun low =>
    nextByte_eq fun shift => nextByte_eq fun width => put_eq dst _ _ ?_
  rw [compile_eq]
  simp only [readValue, List.length_map, guard]
  split <;> rfl

end RegScript.NanoBase.Symbolic.Join
