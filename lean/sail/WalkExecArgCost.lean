import WalkExecReplay

/-! Compute the first call's work threshold from the literal lengths.
  Each operand rounds up independently. Exact payment succeeds. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge ReleaseBatch

variable {work : Work} {dir : ReleaseControl.Directory} {b id arity : UInt8}
  {index count cost : Nat} {program bs rest banks stream : Bytes} {values : List Bytes}
  {effects : ReleaseBatch.Effects ReleaseMachine.State} {st : ReleaseMachine.State}

def literalCost : List Bytes → Nat
  | [] => 0
  | v::vs => VM.units v.length + 1 + literalCost vs

def LoadBalance (budget fee : Nat) : Option ReleaseMachine.State → Prop
  | none => budget < fee
  | some final => budget = fee + final.remaining

theorem LoadBalance.before {budget charged after fee : Nat} {result : Option ReleaseMachine.State}
    (paid : budget = charged + after) (out : LoadBalance after fee result) :
    LoadBalance budget (charged + fee) result := by
  cases result <;> simp only [LoadBalance] at * <;> omega

theorem LoadBalance.exhausted {budget fee : Nat} {result : Option ReleaseMachine.State}
    (out : LoadBalance budget fee result) (limit : budget ≤ fee) :
    ∀ final, result = some final → final.remaining = 0 := by
  rintro final rfl
  rw [LoadBalance] at out
  omega

theorem LiteralEffects.balance (model : LiteralEffects effects)
    (read : readArgs banks.length count bs = some (values.map Arg.literal, rest))
    (limit : index + count ≤ 15) (balance : st.remaining = work.remaining.toNat) :
    LoadBalance st.remaining (literalCost values)
      (loadArgs effects banks (values.map Arg.literal) index st) := by
  induction count generalizing index bs st values work with
  | zero =>
    simp [readArgs] at read
    obtain ⟨rfl, rfl⟩ := read
    simp [loadArgs, literalCost, LoadBalance]
  | succ count ih =>
    cases values with
    | nil => simp [readArgs, Option.bind_eq_some_iff] at read
    | cons v vs =>
      obtain ⟨after, one, more⟩ := readLiterals read
      obtain ⟨_, _, _, _, small, _⟩ := readLiteral one
      simp only [List.map_cons, loadArgs, bind, model.load (index := index) balance (by omega) small, literalCost]
      split
      · rw [Option.bind_none, LoadBalance]; omega
      rename_i paid
      rw [Option.bind_some]
      refine LoadBalance.before ?_ (ih (index := index+1) more (by omega)
        (loadedLiteral.balance (value := v) (index := index) balance (Nat.lt_of_not_ge paid)))
      simp only [loadedLiteral]
      omega

def firstCost (cost : Nat) (b : UInt8) (values : List Bytes) :=
  cost + 1 + (if b = 0x5d then 1 else 0) + literalCost values

theorem LiteralEffects.firstBalance (model : LiteralEffects effects)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (funded : cost < work.remaining.toNat) :
    LoadBalance work.remaining.toNat (firstCost cost b values)
      (recordArgs effects dir.cursorBanks b (values.map Arg.literal)
        (dispatchState (mainState dir stream (work.remaining.toNat-cost)))) := by
  have balance := dispatchState.balance (mainState.balance (dir := dir) (stream := stream)
    (Nat.le_of_lt funded)) (bodyCost.funded funded)
  have limit : 0 + arity.toNat ≤ 15 := by simpa using inputLimit parsed inputs
  unfold recordArgs recordState firstCost
  by_cases batch : b = 0x5d
  · rw [if_pos batch, if_pos batch]
    split
    · rename_i empty
      have last : work.remaining.toNat - cost - 1 = 0 := empty.2
      rw [LoadBalance]; omega
    rename_i paid
    have remaining : work.remaining.toNat - cost - 1 ≠ 0 := fun h => paid ⟨batch, h⟩
    refine LoadBalance.before ?_ (model.balance read limit (dispatchState.balance balance
      (fun h => remaining (balance.trans h))))
    simp only [dispatchState, mainState]
    omega
  rw [if_neg batch, if_neg (fun h => batch h.1), if_neg batch]
  refine LoadBalance.before ?_ (model.balance read limit balance)
  simp only [dispatchState, mainState]
  omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
