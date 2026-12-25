import WalkExecMeteredRange
import WalkExecReservedReplay

/-! Characterize the release state change of an executed range.
  Sequential ranges add costs. A fold over ordinals adds
  the individual visit costs, including early failure. -/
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

structure MeteredState (answers : Tests)
    (st : ReleaseMachine.State) : Prop where
  clean : st.code = []
  agrees : MatchesTests answers st

variable {answers : Tests}

theorem meteredCost.bind (data : MeteredState answers st)
    {run : ReleaseMachine.State → Option ReleaseMachine.State}
    (later : ∀ u, MeteredState answers u → run u = meteredCost rest more u) :
    (meteredCost cost ticks st).bind run = meteredCost (cost+rest) (ticks+more) st := by
  unfold meteredCost
  split
  · rename_i funded
    rw [Option.bind_some, later {st with
      remaining := st.remaining-cost, dispatched := st.dispatched+ticks} ⟨data.clean, ⟨data.agrees.branch, data.agrees.verify⟩⟩, meteredCost]
    simp only [show rest ≤ st.remaining-cost ↔ cost+rest ≤ st.remaining by omega,
      Nat.sub_sub, Nat.add_assoc]
  rw [Option.bind_none, if_neg (by omega)]

theorem meteredCost.fold {fees dispatches : Nat → Nat} (ords : List Nat) (data : MeteredState answers st)
    {body : ReleaseMachine.State → Nat → Option ReleaseMachine.State}
    (each : ∀ u ord, ord ∈ ords → MeteredState answers u →
      body u ord = meteredCost (fees ord) (dispatches ord) u) :
    ords.foldlM body st = meteredCost (ords.map fees).sum (ords.map dispatches).sum st := by
  induction ords generalizing st with
  | nil => simp [meteredCost]
  | cons ord ords ih =>
    rw [List.foldlM_cons, each _ _ List.mem_cons_self data, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons]
    exact meteredCost.bind data fun u h =>
      ih h (fun v i mem => each v i (List.mem_cons_of_mem _ mem))

def VerifyEffects (e : ReleaseControl.Effects ReleaseMachine.State) :=
  ∀ ords pos sel st, st.code = [] →
    e.ordinary ords pos 0x52 [sel] st =
      (verifyCost (SourceOp.value st.registers st.banks ords.head? sel)).bind
        (fun n => meteredCost n 0 st)

structure MeteredEffects (e : ReleaseControl.Effects ReleaseMachine.State) : Prop where
  debit : ∀ n st, e.debit n st = (ReleaseMachine.debit n st).map Prod.snd
  dispatch : ∀ st, e.dispatch st = {st with dispatched := st.dispatched+1}
  reserved : ReservedEffects e
  verifyPolicy : VerifyEffects e
  source : ∀ ids sel st, e.source ids sel st = ReleaseMachine.source ids.head? sel st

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

theorem MeteredEffects.branch {sel : UInt8} {yes : Bool} {n : Nat} {l r : Bytes}
    (model : MeteredEffects e) (ords : List Nat) (ifs : Nat)
    (selected : testSource st.registers st.banks sel ords.head? = some yes) :
    ReleaseReplay.enter e call ords ifs pos 0x53 st (.ordinary (.branch sel n l r bs)) =
      (meteredCost 1 1 st).map (.branch yes) := by
  obtain ⟨value, source, truth⟩ := Option.bind_eq_some_iff.mp selected
  simp only [ReleaseReplay.enter, model.debit, ReleaseMachine.debit, meteredCost]
  split
  · simp [model.dispatch, model.source, SourceOp.value.release, source, truth]
  rfl

theorem BranchPrefix.Read.frame {x : BranchPrefix} (read : x.Read bs)
    (definition : Option Nat) (depth : Nat) (sel : UInt8) :
    ReleaseControl.frame dir definition depth 0x53 (sel::bs) = some (.ordinary
      (.branch sel (1+1+Wire.compactWidth x.left+Wire.compactWidth x.right)
        (x.arm true) (x.arm false) x.tail)) := by
  simp [ReleaseControl.frame, read.release]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
