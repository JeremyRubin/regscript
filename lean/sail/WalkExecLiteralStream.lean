import WalkExecArgCost

/-! Local literal loading changes only registers and work.
  It cannot consume the stream or leave pending operand bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open ReleaseBatch

variable {dir : ReleaseControl.Directory} {program bs rest wire stream : Bytes}
  {cost n j i first pos length fuel : Nat} {b id arity : UInt8} {args : List Arg}
  {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State} {st final : ReleaseMachine.State}
  {defs : List ReleaseControl.Routine} {defn : ReleaseControl.Routine}
variable {work : CSource.Charge.Work} {index count : Nat} {values : List Bytes}
  {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}

theorem LiteralEffects.kept (model : LiteralEffects effects)
    (read : readArgs banks.length count bs = some (values.map Arg.literal, rest))
    (limit : index+count ≤ 15) (balance : st.remaining = work.remaining.toNat)
    (loaded : loadArgs effects banks (values.map Arg.literal) index st = some final) :
    final.stream = st.stream ∧ final.code = st.code := by
  induction count generalizing index bs st values work with
  | zero =>
    simp [readArgs] at read
    obtain ⟨rfl, rfl⟩ := read
    simp [loadArgs] at loaded
    subst final
    exact ⟨rfl,rfl⟩
  | succ count ih =>
    cases values with
    | nil => simp [readArgs, Option.bind_eq_some_iff] at read
    | cons v vs =>
      obtain ⟨after, one, more⟩ := readLiterals read
      obtain ⟨_, _, _, _, small, _⟩ := readLiteral one
      simp only [List.map_cons, loadArgs, bind,
        model.load (index := index) balance (by omega) small] at loaded
      split at loaded
      · contradiction
      rename_i paid
      rw [Option.bind_some] at loaded
      exact ih (st := loadedLiteral st index v) (index := index+1) more (by omega)
        (loadedLiteral.balance (value := v) (index := index) balance (Nat.lt_of_not_ge paid)) loaded

theorem LiteralEffects.recordKept (model : LiteralEffects effects)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (funded : cost < work.remaining.toNat)
    (loaded : recordArgs effects dir.cursorBanks b (values.map Arg.literal)
      (dispatchState (mainState dir stream (work.remaining.toNat-cost))) = some final) :
    final.stream = stream ∧ final.code = [] := by
  have balance := dispatchState.balance (mainState.balance (dir := dir) (stream := stream)
    (Nat.le_of_lt funded)) (bodyCost.funded funded)
  have limit : 0+arity.toNat ≤ 15 := by simpa using inputLimit parsed inputs
  unfold recordArgs at loaded
  split at loaded
  · contradiction
  rename_i paid
  unfold recordState at loaded
  split at loaded
  · rename_i batch
    exact model.kept read limit (dispatchState.balance balance
      (fun h => paid ⟨batch, balance.trans h⟩)) loaded
  exact model.kept read limit balance loaded

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
