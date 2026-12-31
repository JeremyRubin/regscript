import RegScript.Extensions.Instructions
import WalkExecArgPaths
import RegScript.ReleaseReplayCorrect

/-! Identify the very first record in a scanned main body. Failure
  in its arguments or in the callee prevents execution of all later
  instructions, even when the rest of a batch is nonempty. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge ReleaseBatch

variable {program stream bs rest : Bytes} {work : Work} {dir : ReleaseControl.Directory}
  {b id arity : UInt8} {st : ReleaseMachine.State} {cost : Nat} {defs : List ReleaseControl.Routine}

variable {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State} {args : List Arg}

/-- A direct call has already paid for dispatch. A batch record
    pays a second debit before touching its arguments. -/
def recordArgs (effects : ReleaseBatch.Effects ReleaseMachine.State) (banks : Bytes)
    (b : UInt8) (args : List Arg) (st : ReleaseMachine.State) : Option ReleaseMachine.State :=
  if b = 0x5d ∧ st.remaining = 0 then none
  else loadArgs effects banks args 0 (recordState st b)

def invokeRecord (effects : ReleaseBatch.Effects ReleaseMachine.State) (banks : Bytes)
    (b id : UInt8) (args : List Arg) (st : ReleaseMachine.State) : Option ReleaseMachine.State :=
  (recordArgs effects banks b args st).bind (effects.call id.toNat)

def UnitDispatch (e : ReleaseControl.Effects ReleaseMachine.State) :=
  ∀ st : ReleaseMachine.State, (e.debit 1 st).map e.dispatch =
    if st.remaining = 0 then none else some (dispatchState st)

private theorem firstRecord (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (args,rest)) :
    ReleaseBatch.record (ReleaseControl.arities dir) dir.cursorBanks.length (id::bs) =
      some (⟨id.toNat,args⟩,rest) := by
  simp only [ReleaseBatch.record, inputs, bind, Option.bind_some, read, pure]

private theorem directReject {restore : Bool}
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (args,rest))
    (failed : (loadArgs (ReleaseControl.callEffects e call [] 0) dir.cursorBanks args 0 st).bind
      (call [] 0 id.toNat) = none)
    (f : ReleaseControl.Frame)
    (parsed : ReleaseControl.directFrame dir none restore (id::bs) = some f) :
    (∃ a rest, f = .special a rest ∧ ReleaseControl.runAtom e call [] 0 0 st a = none) := by
  simp only [ReleaseControl.directFrame, Option.isNone_none, Bool.or_true, guard,
    ↓reduceIte, pure, bind, Option.bind_some, firstRecord inputs read,
    ReleaseControl.callMarker, Bool.false_eq_true] at parsed
  by_cases good : id.toNat < dir.routines.length
  · rw [if_pos good, Option.bind_some] at parsed
    cases mask : dir.returns[id.toNat]? with
    | none => rw [mask] at parsed; contradiction
    | some mask =>
      rw [mask] at parsed
      cases parsed
      refine ⟨_, _, rfl, ?_⟩
      simp only [ReleaseControl.runAtom, ReleaseControl.runDirect, bind]
      rw [← Option.bind_assoc, failed, Option.bind_none]
  · rw [if_neg good] at parsed
    contradiction

private theorem batchReject (dispatch : UnitDispatch e)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (args,rest))
    (failed : invokeRecord (ReleaseControl.callEffects e call [] 0)
      dir.cursorBanks 0x5d id args st = none)
    (f : ReleaseControl.Frame)
    (parsed : ReleaseControl.batchFrame dir none (id::bs) = some f) :
    f = .ordinary .success ∨
      ∃ a rest, f = .special a rest ∧ ReleaseControl.runAtom e call [] 0 0 st a = none := by
  simp only [ReleaseControl.batchFrame, ReleaseBatch.read, List.length_cons, records,
    firstRecord inputs read, bind, Option.bind_some, ReleaseControl.callMarker,
    Bool.false_eq_true, ↓reduceIte] at parsed
  split at parsed
  · contradiction
  cases more : records (ReleaseControl.arities dir) dir.cursorBanks.length
      (ReleaseControl.callMarker dir none) bs.length rest with
  | none => rw [more] at parsed; contradiction
  | some result =>
    rw [more] at parsed
    cases result with
    | marker => exact Or.inl (Option.some.inj parsed.symm)
    | parsed cs suffix =>
      right
      cases parsed
      refine ⟨_, _, rfl, ?_⟩
      have step := dispatch st
      simp only [invokeRecord, recordArgs, true_and, recordState, ↓reduceIte] at failed
      simp only [ReleaseControl.runAtom, ReleaseBatch.execute, ReleaseBatch.visit,
        ReleaseBatch.invoke, bind]
      dsimp only [ReleaseControl.callEffects] at failed ⊢
      cases debit : e.debit 1 st with
      | none => rfl
      | some paid =>
        rw [debit, Option.map_some] at step
        split at step
        · contradiction
        rename_i room
        rw [if_neg room] at failed
        simp only [Option.bind_some, Option.some.inj step, failed, Option.bind_none]

private theorem frameReject (dispatch : UnitDispatch e) (kind : IsCall b)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (args,rest))
    (failed : invokeRecord (ReleaseControl.callEffects e call [] 0) dir.cursorBanks b id args st = none)
    (f : ReleaseControl.Frame)
    (parsed : Extensions.reader dir none 0 b (id::bs) = some f) :
    f = .ordinary .success ∨
      ∃ a rest, f = .special a rest ∧ ReleaseControl.runAtom e call [] 0 0 st a = none := by
  rcases kind with rfl | rfl | rfl
  · exact .inr (directReject (restore := false) inputs read failed f parsed)
  · exact batchReject dispatch inputs read failed f parsed
  · exact .inr (directReject (restore := true) inputs read failed f parsed)

theorem firstRejected {main : List ReleaseControl.Instr}
    (scan : ReleaseControl.scan dir none dir.main Extensions.reader = .code main)
    (head : dir.main = b::id::bs) (kind : IsCall b)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (args,rest))
    (dispatch : UnitDispatch e) (funded : st.remaining ≠ 0)
    (failed : invokeRecord (ReleaseControl.callEffects e call [] 0) dir.cursorBanks b id args
      (dispatchState st) = none) :
    ReleaseControl.execList e call [] 0 st main = none := by
  rw [ReleaseReplay.range_eq dir none e call dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
  simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some, head, List.length_cons,
    ReleaseReplay.range, bind]
  cases parsed : Extensions.reader dir none 0 b (id::bs) with
  | none => rfl
  | some f =>
    have step := dispatch st
    rw [if_neg funded] at step
    have stop : ReleaseReplay.enter e call [] 0 0 b st f = none := by
      unfold ReleaseReplay.enter
      cases paid : e.debit 1 st with
      | none => rfl
      | some charged =>
        rw [paid, Option.map_some] at step
        rcases frameReject dispatch kind inputs read failed f parsed with rfl | ⟨a, rest, rfl, out⟩
        · rfl
        simp only [bind, Option.bind_some, Option.some.inj step, out, Option.bind_none]
    rw [Option.bind_some, stop]
    rfl

theorem preflightDecision.rejectRecord
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (ready : ReleaseControl.definitionsUsing Extensions.reader dir = some (.ready defs))
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (args,rest))
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (dispatch : UnitDispatch ((services {host with program}).located dir))
    (failed : let ops := (services {host with program}).located dir
      invokeRecord (ReleaseControl.callEffects ops (ReleaseControl.invoke ops defs) [] 0)
        dir.cursorBanks b id args (dispatchState (mainState dir stream (work.remaining.toNat-cost))) =
          none) :
    ReleaseInterpreter.runWithEffects services Extensions.reader host program stream
      work.remaining.toNat = none := by
  obtain ⟨_, _, main, _, _, _, scan⟩ := preflightDecision.complete live
  have positive : (mainState dir stream (work.remaining.toNat-cost)).remaining ≠ 0 :=
    Nat.ne_of_gt (Nat.sub_pos_of_lt funded)
  have stop := firstRejected scan head kind inputs read dispatch positive failed
  unfold mainState at stop
  unfold ReleaseInterpreter.runWithEffects
  simp only [parsed, bind, Option.bind_some, guard, Nat.le_of_lt funded, ↓reduceIte, pure,
    ready, scan, stop, Option.bind_none]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
