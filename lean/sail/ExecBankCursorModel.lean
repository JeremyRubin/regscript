import ExecBankCursorMath
import RegScript.ReleaseBankOps

/-! Relate the linked helper to cursor movement and a subsequent live-bank check. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseMachine

variable {selector prev n count value : Nat} {st : State}

private theorem liftState (x : Option Nat) (st : State) :
    (liftM x : ReleaseMachine.Op Nat) st = x.map (fun v => (v,st)) := by cases x <;> rfl

theorem move (read : st.ages[(selector-1)/2]? = some prev) (n : Nat) :
    moveCursor selector n st =
      let next := target selector prev n
      if 0 ≤ next ∧ next < 2^32 then
        some (next.toNat,{st with ages := st.ages.set ((selector-1)/2) next.toNat})
      else none := by
  simp only [moveCursor, bind, StateT.bind, show (MonadState.get : ReleaseMachine.Op State) st = some (st,st) from rfl,
    Option.bind_some,liftState,read,Option.map_some,guard,target]
  split <;> split <;> rfl

/-- The helper checks the bank count before committing. The interpreter
    checks it at the following read or replacement. Both reject an
    out-of-range age and retain no state on that path. -/
theorem resolved_move (read : st.ages[(selector-1)/2]? = some prev)
    (bound : count ≤ 2^32) (n : Nat) :
    (resolved selector prev n count).map (fun x =>
      (x,{st with ages := st.ages.set ((selector-1)/2) x})) =
    (moveCursor selector n st).bind fun (x, next) =>
      if x < count then some (x, next) else none := by
  rw [move read n]
  dsimp only [resolved]
  split
  · rename_i checked
    rw [if_pos (show 0 ≤ target selector prev n ∧ target selector prev n < 2^32 by omega)]
    simp only [Option.map_some, Option.bind_some, if_pos checked.2]
  rename_i invalid
  split
  · simp only [Option.map_none, Option.bind_some, if_neg (show ¬(target selector prev n).toNat < count by omega)]
  rfl

theorem resolved_bind {α : Type} (read : st.ages[(selector-1)/2]? = some prev)
    (bound : count ≤ 2^32) (n : Nat) (run : Nat → State → Option α)
    (reject : ∀ x, count ≤ x → run x {st with ages := st.ages.set ((selector-1)/2) x} = none) :
    ((moveCursor selector n st).bind fun (x, next) => run x next) =
    ((resolved selector prev n count).bind fun x =>
      run x {st with ages := st.ages.set ((selector-1)/2) x}) := by
  rw [move read n]
  dsimp only [resolved]
  split
  · split
    · rfl
    exact reject _ (by omega)
  rw [if_neg (show ¬(0 ≤ target selector prev n ∧ (target selector prev n).toNat < count) by omega)]
  rfl

theorem resolved_live (hit : resolved selector prev n count = some value) : value < count := by
  dsimp only [resolved] at hit
  split at hit <;> cases hit
  exact (by assumption : 0 ≤ target selector prev n ∧ (target selector prev n).toNat < count).2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
