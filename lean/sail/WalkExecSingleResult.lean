import WalkExecSingleReplay
import WalkExecBodySuffix
import WalkExecLiteralStream

/-! Reduce the interpreter's acceptance bit to the same record
  result, invocation guard, budget and stream tests as the walk. -/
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

theorem preflightDecision.singleOK {work : CSource.Charge.Work} {values : List Bytes}
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (ready : ReleaseControl.definitionsUsing ReleaseControl.frame dir = some (.ready defs))
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs =
      some (values.map Arg.literal, recordTail b rest))
    (found : defs[id.toNat]? = some defn)
    (compiled : ReleaseControl.routineUsing ReleaseControl.frame dir (first,wire) = some defn)
    (ops : ReservedList wire n) (suffix : ReservedList rest j)
    (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (dispatch : UnitDispatch ((services {host with program}).located dir))
    (effects : ReservedEffects ((services {host with program}).located dir))
    (routine : ReservedEffects (((services {host with program}).located dir).callee id.toNat))
    (restore : RestoreFields ((services {host with program}).located dir))
    (model : let e := (services {host with program}).located dir
      LiteralEffects (ReleaseControl.callEffects e (ReleaseControl.invoke e defs) [] 0)) :
    let e := (services {host with program}).located dir
    (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat).isSome =
      reservedCallOK dir.routines.length defn.peak n j length pos
        (recordArgs (ReleaseControl.callEffects e (ReleaseControl.invoke e defs) [] 0)
          dir.cursorBanks b (values.map Arg.literal)
          (dispatchState (mainState dir stream (work.remaining.toNat-cost)))) := by
  obtain ⟨_, _, main, _, _, _, scan⟩ := preflightDecision.complete live
  let e := (services {host with program}).located dir
  let start := mainState dir stream (work.remaining.toNat-cost)
  have more : start.remaining ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt funded)
  obtain ⟨mask, splitCall⟩ :=
    kind.replay dispatch parsed scan head more inputs read (ReleaseControl.invoke e defs)
  dsimp only
  rw [preflightDecision.accept live parsed ready scan services host stream, splitCall]
  cases loaded : recordArgs _ _ _ _ _ with
  | none => rfl
  | some st =>
    obtain ⟨kept, clean⟩ := model.recordKept parsed inputs read funded loaded
    have inside := (List.getElem?_eq_some_iff.mp inputs).choose
    rw [ReleaseControl.arities, List.length_map,
      (NanoBase.DirectorySpans.facts parsed).arities] at inside
    have room : rest.length ≤ (id::bs).length := by
      have bound := (args_suffix _ _ _ _ _ read).length_le
      unfold recordTail at bound
      rw [List.length_cons]
      split at bound
      · rw [List.length_cons] at bound; omega
      omega
    rw [Option.bind_some]
    exact ops.followedBy suffix found compiled inside dispatch effects routine restore clean
      (by rw [kept]; exact remaining) room _ mask _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
