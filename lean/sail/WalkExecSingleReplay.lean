import WalkExecSingleFrame

/-! Split a scanned main at its first direct or single-record call.
  Preserve the saved machine for RESTORE and the byte offset for
  the continuation. No assumption on the callee or suffix is needed. -/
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
variable {work : CSource.Charge.Work} {main : List ReleaseControl.Instr}

theorem IsCall.replay (kind : IsCall b) (dispatch : UnitDispatch e)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (scan : ReleaseControl.scan dir none dir.main Extensions.reader = .code main)
    (head : dir.main = b::id::bs) (funded : st.remaining ≠ 0)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (args,recordTail b rest))
    (call : ReleaseControl.Invoke ReleaseMachine.State) :
    ∃ mask, ReleaseControl.execList e call [] 0 st main =
      (recordArgs (ReleaseControl.callEffects e call [] 0) dir.cursorBanks b args
        (dispatchState st)).bind fun loaded =>
        (call [] 0 id.toNat loaded).bind fun result =>
          ReleaseReplay.range dir none e call (id::bs).length (0+1+(id::bs).length-rest.length)
            ⟨0,0⟩ rest [] 0 (finishRecord e b mask (dispatchState st) result) Extensions.reader := by
  obtain ⟨atom, mask, frame, single⟩ := kind.single dispatch parsed inputs read call
  have paid := dispatch st
  rw [if_neg funded] at paid
  obtain ⟨charged, debit, billed⟩ := Option.map_eq_some_iff.mp paid
  refine ⟨mask, ?_⟩
  rw [ReleaseReplay.range_eq dir none e call dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
  simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some, head, List.length_cons,
    ReleaseReplay.range, frame, ReleaseReplay.enter, debit, billed, single, bind, pure,
    invokeRecord, Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
  rfl

theorem preflightDecision.accept
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (ready : ReleaseControl.definitionsUsing Extensions.reader dir = some (.ready defs))
    (scan : ReleaseControl.scan dir none dir.main Extensions.reader = .code main)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : Bytes) :
    let ops := (services {host with program}).located dir
    (ReleaseInterpreter.runWithEffects services Extensions.reader host program stream
      work.remaining.toNat).isSome =
      (ReleaseControl.execList ops (ReleaseControl.invoke ops defs) [] 0
        (mainState dir stream (work.remaining.toNat-cost)) main).any (·.stream.isEmpty) := by
  obtain ⟨_, _, _, valid, enough, _⟩ := preflightDecision.complete live
  rw [parsed] at valid
  cases valid
  unfold ReleaseInterpreter.runWithEffects mainState
  simp only [parsed, bind, Option.bind_some, guard, enough, ↓reduceIte, pure, ready, scan]
  cases ReleaseControl.execList _ _ _ _ _ _ with
  | none => rfl
  | some result => by_cases val : result.stream = [] <;> simp [val, Option.any, failure]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
