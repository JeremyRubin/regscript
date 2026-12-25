import WalkExecReservedList
import WalkExecReplay

/-! Replay the same byte pairs with the release effects. Keep all
  other state unchanged, including the stream and the registers. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge ReleaseBatch

variable {program stream bs : Bytes} {work : Work} {dir : ReleaseControl.Directory}
  {b x : UInt8} {st : ReleaseMachine.State} {cost n pos fuel : Nat}
  {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

def ReservedEffects (e : ReleaseControl.Effects ReleaseMachine.State) :=
  ∀ ords pos b x st, IsReserved b → e.ordinary ords pos b [x] st = some {st with code := []}

theorem IsReserved.frame (op : IsReserved b) (dir : ReleaseControl.Directory)
    (definition : Option Nat) (loops : Nat) (x : UInt8) (bs : Bytes) :
    ReleaseControl.frame dir definition loops b (x::bs) = some (.ordinary (.op [x] bs)) := by
  rcases op with rfl|rfl <;> rfl

theorem IsReserved.enter (op : IsReserved b) (dispatch : UnitDispatch e)
    (effects : ReservedEffects e) (ords : List Nat) (ifs : Nat) :
    ReleaseReplay.enter e call ords ifs pos b st (.ordinary (.op [x] bs)) =
      if st.remaining = 0 then none else
        some (.atom {dispatchState st with code := []}) := by
  have step := dispatch st
  unfold ReleaseReplay.enter
  cases paid : e.debit 1 st with
  | none =>
    rw [paid, Option.map_none] at step
    split at step <;> simp_all
  | some charged =>
    rw [paid, Option.map_some] at step
    split at step
    · contradiction
    rename_i more
    simp only [bind, Option.bind_some, Option.some.inj step, effects _ _ _ _ _ op, if_neg more]
    rfl

def afterUnits (st : ReleaseMachine.State) (n : Nat) : ReleaseMachine.State :=
  {st with remaining := st.remaining-n, dispatched := st.dispatched+n}

theorem ReservedList.range (ops : ReservedList bs n) (dispatch : UnitDispatch e)
    (effects : ReservedEffects e) (definition : Option Nat) (depth : ReleaseControl.Depth)
    (ords : List Nat) (ifs : Nat) (room : bs.length ≤ fuel) (clean : st.code = []) :
    ReleaseReplay.range dir definition e call fuel pos depth bs ords ifs st =
      if n ≤ st.remaining then some (afterUnits st n) else none := by
  induction ops generalizing pos fuel st with
  | nil => simp [ReleaseReplay.range, afterUnits]
  | @cons b x bs n op _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [ReleaseReplay.range, op.frame]
      simp only [bind, Option.bind_some, op.enter dispatch effects]
      split
      · rename_i empty
        simp [empty]
      rename_i more
      simp only [Option.bind_some, List.length_singleton]
      rw [ih (by simp only [List.length_cons] at room; omega) rfl]
      have enough : n ≤ st.remaining-1 ↔ n+1 ≤ st.remaining := by omega
      have same : afterUnits {dispatchState st with code := []} n = afterUnits st (n+1) := by
        simp only [afterUnits, dispatchState, Nat.sub_sub, Nat.add_assoc, Nat.add_comm 1 n, clean]
      rw [same]
      simp only [dispatchState, enough]

theorem preflightDecision.reserved {length : Nat}
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (ops : ReservedList dir.main n) (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (dispatch : UnitDispatch ((services {host with program}).located dir))
    (effects : ReservedEffects ((services {host with program}).located dir)) :
    (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat).isSome =
      decide (n ≤ (bodyCost work cost).remaining.toNat ∧ pos = length) := by
  obtain ⟨_, defs, main, valid, enough, ready, scan⟩ := preflightDecision.complete live
  rw [parsed] at valid
  cases valid
  let start := mainState dir stream (work.remaining.toNat-cost)
  let e := (services {host with program}).located dir
  have exec : ReleaseControl.execList e (ReleaseControl.invoke e defs) [] 0 start main =
      if n ≤ (bodyCost work cost).remaining.toNat then some (afterUnits start n) else none := by
    rw [ReleaseReplay.range_eq dir none e _ dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
    simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some]
    rw [ops.range dispatch effects none _ [] 0 (Nat.le_refl _) rfl]
    exact congrArg (fun j => if n ≤ j then some (afterUnits start n) else none)
      (mainState.balance (dir := dir) (stream := stream) enough)
  unfold start mainState e at exec
  unfold ReleaseInterpreter.runWithEffects
  simp only [parsed, bind, Option.bind_some, guard, enough, ↓reduceIte, pure, ready, scan, exec]
  by_cases funded : n ≤ (bodyCost work cost).remaining.toNat
  · cases stream <;> simp [funded, afterUnits, remaining]
  simp [funded]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
