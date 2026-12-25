import WalkExecAllBankState
import WalkExecAllBankModel

/-! Connect the two final stores in deque_push to the logical order.
  Each changes exactly one of the two mutable row fields. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v : Registers} {m : RAM} {k : Scope} {b : UInt8}
  {lengths storage slots pos cursor cost pc : Nat} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {work : Work} {calls : UInt32}
  {st : State} {rest : Bytes}
open SourceOp

variable {a z : RAM} {id start push first p i : Nat} {s back : Cpu} {u w : Registers}
  {bank : ReleaseMachine.Bank} {d : ReleaseDirectory.Bank} {xs : Bytes}
  {replace : Bool} {effects : ReleaseControl.Effects State} {defs : List Routine}

def pushedValues (bank : ReleaseMachine.Bank) (xs : Bytes) :=
  (if bank.values.length < bank.shape.capacity then bank.values else bank.values.drop 1) ++ [xs]

theorem pushSpec (bank : ReleaseMachine.Bank) (xs : Bytes) (replace : Bool) :
    BankStorage.push bank.shape replace xs bank.values =
      if PushOp.Allowed replace bank xs then some (pushedValues bank xs) else none := by
  unfold BankStorage.push
  simp [guard, PushOp.Allowed, pushedValues, and_comm]
  split <;> rfl

theorem commitRowFields {domain : Nat → Prop} {row storage : Nat}
    (data : PushOp.Bank domain m row lengths storage bank d first)
    (same : ∀ j, row ≤ j → j < row+24 → z j = m j) (xs : Bytes) :
    let a := PushOp.commitRow z row first bank.values.length d.capacity
    let i := Deque.index first bank.values.length d.capacity
    let values := pushedValues bank xs
    ∃ next, (next < d.capacity ∧ values.length ≤ d.capacity ∧
        BankIndices bank.values values first next d.capacity (some (i,xs))) ∧
      readLE a 4 (row+8) = next ∧ readLE a 4 (row+12) = values.length := by
  have := data.row.small
  have := data.row.cursor
  have := data.row.live
  simp only [pushedValues, data.capacity, PushOp.commitRow]
  by_cases space : bank.values.length < d.capacity
  · rw [if_pos space, if_pos space]
    refine ⟨first, BankIndices.append data.row.cursor space xs, ?_, ?_⟩
    · unfold PushOp.increment
      refine (read_same _ _ ?_).trans data.row.start
      intro j lo hi
      exact (store_outside _ _ _ _ _ (by omega)).trans (same j (by omega) (by omega))
    rw [List.length_append, List.length_singleton]
    exact read_store _ _ _ _ (by change bank.values.length+1 < 2^32; omega)
  rw [if_neg space, if_neg space]
  have full : bank.values.length = d.capacity := by omega
  have plan := BankIndices.overwrite data.row.cursor full xs
  refine ⟨_, plan, read_store _ _ _ _ ?_, ?_⟩
  · have := plan.1
    change Deque.index first 1 d.capacity < 2^32
    omega
  rw [List.length_append, List.length_drop, List.length_singleton, Nat.sub_add_cancel (by omega)]
  refine (read_same _ _ ?_).trans data.row.countEq
  intro j lo hi
  exact (store_outside _ _ _ _ _ (by omega)).trans (same j (by omega) (by omega))

theorem pushRowTouch (v : Registers) (id first count capacity : Nat) (z : RAM) :
    BankTouch v id (PushOp.commitRow z (poolBase v+24 * id) first count capacity) z := by
  intro j _ away
  unfold PushOp.commitRow
  split <;> exact store_outside _ _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
