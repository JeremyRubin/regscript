import WalkExecMeteredRange
import WalkExecReservedReplay

/-! Characterize the release state change of a fixed-cost range.
  Sequential ranges add costs. A fold over ordinals multiplies
  both totals by the number of visits, including early failure. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open ReleaseBatch

variable {program stream bs : Bytes} {work : CSource.Charge.Work}
  {dir : ReleaseControl.Directory} {x : Prefix} {b arg : UInt8}
  {st : ReleaseMachine.State} {depth cost ticks rest more pos fuel : Nat}
  {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

def meteredCost (cost ticks : Nat) (st : ReleaseMachine.State) : Option ReleaseMachine.State :=
  if cost ≤ st.remaining then
    some {st with remaining := st.remaining-cost, dispatched := st.dispatched+ticks}
  else none

theorem meteredCost.bind (clean : st.code = [])
    {run : ReleaseMachine.State → Option ReleaseMachine.State}
    (later : ∀ u, u.code = [] → run u = meteredCost rest more u) :
    (meteredCost cost ticks st).bind run = meteredCost (cost+rest) (ticks+more) st := by
  unfold meteredCost
  split
  · rename_i funded
    rw [Option.bind_some, later {st with
      remaining := st.remaining-cost, dispatched := st.dispatched+ticks} clean, meteredCost]
    simp only [show rest ≤ st.remaining-cost ↔ cost+rest ≤ st.remaining by omega,
      Nat.sub_sub, Nat.add_assoc]
  rw [Option.bind_none, if_neg (by omega)]

theorem meteredCost.fold (ords : List Nat) (clean : st.code = [])
    {body : ReleaseMachine.State → Nat → Option ReleaseMachine.State}
    (each : ∀ u ord, u.code = [] → body u ord = meteredCost cost ticks u) :
    ords.foldlM body st = meteredCost (ords.length*cost) (ords.length*ticks) st := by
  induction ords generalizing st with
  | nil => simp [meteredCost]
  | cons ord ords ih =>
    rw [List.foldlM_cons, each _ _ clean, List.length_cons, Nat.succ_mul _ cost,
      Nat.succ_mul _ ticks, Nat.add_comm _ cost, Nat.add_comm _ ticks]
    exact meteredCost.bind clean (fun u h => ih h)

structure MeteredEffects (e : ReleaseControl.Effects ReleaseMachine.State) : Prop where
  debit : ∀ n st, e.debit n st = (ReleaseMachine.debit n st).map Prod.snd
  dispatch : ∀ st, e.dispatch st = {st with dispatched := st.dispatched+1}
  reserved : ReservedEffects e

theorem MeteredEffects.unit (model : MeteredEffects e) : UnitDispatch e := by
  intro st
  rw [model.debit, ReleaseMachine.debit]
  split
  · rw [if_neg (by omega), Option.map_some, Option.map_some, model.dispatch]
    rfl
  rw [if_pos (by omega)]
  rfl

theorem MeteredEffects.pair (model : MeteredEffects e) (kind : IsReserved b)
    (ords : List Nat) (ifs : Nat) (clean : st.code = []) :
    ReleaseReplay.enter e call ords ifs pos b st (.ordinary (.op [arg] bs)) =
      (meteredCost 1 1 st).map .atom := by
  rw [kind.enter model.unit model.reserved, meteredCost]
  split
  · rw [if_neg (by omega)]
    rfl
  rw [if_pos (by omega)]
  simp [dispatchState, clean]

theorem MeteredEffects.loop (model : MeteredEffects e) (ords : List Nat) (ifs : Nat)
    (fits : x.width.toNat ≤ x.rest.length) (positive : x.width.toNat ≠ 0) :
    ReleaseReplay.enter e call ords ifs pos 0x50 st (.ordinary x.frame) =
      (meteredCost (VM.units x.width.toNat+1) 1 st).map .loop := by
  rw [VM.units]
  simp only [ReleaseReplay.enter, Prefix.frame, List.length_take, Nat.min_eq_left fits,
    model.debit, ReleaseMachine.debit, meteredCost]
  split
  · simp only [Option.map_some, bind, Option.bind_some, guard, Nat.pos_of_ne_zero positive,
      ↓reduceIte, pure, model.dispatch]
    split
    · split
      · simp [Nat.sub_sub, Nat.add_comm 1]
      omega
    split
    · omega
    rfl
  split
  · omega
  rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
