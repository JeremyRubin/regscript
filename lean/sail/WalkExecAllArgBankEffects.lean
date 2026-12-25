import WalkExecArgEffects
import ExecBankCursorModel

/-! Reduce a bank argument to a cursor operation followed by a literal payment and write. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st : ReleaseMachine.State} {selector n index prev : Nat} {b : UInt8}
  {bank : ReleaseMachine.Bank}

structure BankArgEffects (effects : ReleaseBatch.Effects ReleaseMachine.State) : Prop
    extends LiteralEffects effects where
  move : ∀ selector n s, effects.move selector n s = ReleaseMachine.moveCursor selector n s
  peek : ∀ id age s, effects.peek id age s = (ReleaseMachine.peek id age s).map Prod.fst

private theorem BankArgEffects.read (model : BankArgEffects effects)
    (found : st.banks[b.toNat]? = some bank) (age : Nat) :
    effects.peek b.toNat age st = bank.values.reverse[age]? := by
  rw [model.peek]
  simp only [ReleaseMachine.peek, ReleaseMachine.bank, bind, StateT.bind, found, Option.bind_some,
    pure, BankStorage.peek]
  cases bank.values.reverse[age]? <;> rfl

private theorem BankArgEffects.loadMove (model : BankArgEffects effects)
    (binding : banks[(selector-1)/2]? = some b) :
    ReleaseBatch.load effects banks index st (.fromBank selector n) =
      (ReleaseMachine.moveCursor selector n st).bind fun (age, next) =>
        (effects.peek b.toNat age next).bind fun xs =>
          ReleaseBatch.load effects banks index next (.literal xs) := by
  simp only [ReleaseBatch.load, bind, binding, Option.bind_some, model.move]
  cases ReleaseMachine.moveCursor selector n st with
  | none => rfl
  | some pair =>
    obtain ⟨age, next⟩ := pair
    simp only [Option.bind_some]
    cases effects.peek b.toNat age next <;> rfl

theorem BankArgEffects.loadBank (model : BankArgEffects effects)
    (binding : banks[(selector-1)/2]? = some b)
    (found : st.banks[b.toNat]? = some bank) (previous : st.ages[(selector-1)/2]? = some prev)
    (bounded : bank.values.length < 2^32) :
    ReleaseBatch.load effects banks index st (.fromBank selector n) =
      (BankOp.Cursor.resolved selector prev n bank.values.length).bind fun age =>
        bank.values.reverse[age]?.bind fun xs =>
          ReleaseBatch.load effects banks index
            {st with ages := st.ages.set ((selector-1)/2) age} (.literal xs) := by
  let next := fun age => {st with ages := st.ages.set ((selector-1)/2) age}
  have peek (age : Nat) : effects.peek b.toNat age (next age) = bank.values.reverse[age]? :=
    model.read (st := next age) found age
  let run := fun age s => (effects.peek b.toNat age s).bind fun xs =>
    ReleaseBatch.load effects banks index s (.literal xs)
  have reject (age : Nat) (bad : bank.values.length ≤ age) : run age (next age) = none := by
    unfold run
    rw [peek, List.getElem?_eq_none (by simpa using bad)]
    rfl
  rw [model.loadMove binding, BankOp.Cursor.resolved_bind previous (Nat.le_of_lt bounded) n run reject]
  cases BankOp.Cursor.resolved selector prev n bank.values.length with
  | none => rfl
  | some age =>
    change run age (next age) = _
    unfold run
    rw [peek]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
