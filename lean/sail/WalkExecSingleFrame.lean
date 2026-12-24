import WalkExecReplay
import WalkExecResumeBytes

/-! Decode one direct call or a BATCH containing one record.
  Isolate the additional BATCH debit and the RESTORE mask from
  the common invocation, preserving the exact following bytes. -/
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

def finishRecord (e : ReleaseControl.Effects ReleaseMachine.State) (b : UInt8) (mask : Nat)
    (saved result : ReleaseMachine.State) :=
  if b = 0x5e then e.restore mask saved result else result

theorem IsCall.single (kind : IsCall b) (dispatch : UnitDispatch e)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (args,recordTail b rest))
    (call : ReleaseControl.Invoke ReleaseMachine.State) :
    ∃ atom mask, ReleaseControl.frame dir none 0 b (id::bs) = some (.special atom rest) ∧
      ∀ st, ReleaseControl.runAtom e call [] 0 0 st atom =
        (invokeRecord (ReleaseControl.callEffects e call [] 0) dir.cursorBanks b id args st).map
          (fun result => finishRecord e b mask st result) := by
  have facts := NanoBase.DirectorySpans.facts parsed
  have inside := (List.getElem?_eq_some_iff.mp inputs).choose
  rw [ReleaseControl.arities, List.length_map, facts.arities] at inside
  have present : id.toNat < dir.returns.length := facts.returns.symm ▸ inside
  have mask := List.getElem?_eq_getElem present
  have one : ReleaseBatch.record (ReleaseControl.arities dir) dir.cursorBanks.length (id::bs) =
      some (⟨id.toNat,args⟩,recordTail b rest) := by
    simp only [ReleaseBatch.record, inputs, bind, Option.bind_some, read, pure]
  rcases kind with rfl|rfl|rfl
  · refine ⟨.call ⟨⟨id.toNat,args⟩, dir.cursorBanks, none⟩, 0, ?_, ?_⟩
    · change ReleaseControl.directFrame dir none false (id::bs) = _
      simp [ReleaseControl.directFrame, one, inside, ReleaseControl.callMarker, mask, recordTail, guard]
    intro st
    simp [ReleaseControl.runAtom, ReleaseControl.runDirect, invokeRecord, recordArgs, recordState,
      ReleaseControl.callEffects, finishRecord, bind, Option.map_eq_bind, Function.comp_def]
  · have nonempty : bs ≠ [] := by
      have h := (args_suffix _ _ _ _ _ read).length_le
      simp [recordTail] at h
      exact List.ne_nil_of_length_pos (by omega)
    have low : id ≠ 255 := by
      intro full
      rw [full] at inside
      exact (Nat.not_lt_of_le facts.routines) inside
    refine ⟨.batch ⟨dir.cursorBanks, ReleaseControl.arities dir, [⟨id.toNat,args⟩]⟩, 0, ?_, ?_⟩
    · change ReleaseControl.batchFrame dir none (id::bs) = _
      cases bs with
      | nil => contradiction
      | cons h t =>
        simp [ReleaseControl.batchFrame, ReleaseBatch.read, records, low, one,
          ReleaseControl.callMarker, recordTail, prepend, finish]
    intro st
    have step := dispatch st
    simp only [ReleaseControl.runAtom, ReleaseBatch.execute, ReleaseBatch.visit, ReleaseBatch.invoke,
      invokeRecord, recordArgs,
      recordState, true_and, ↓reduceIte, bind]
    dsimp only [ReleaseControl.callEffects]
    cases debit : e.debit 1 st with
    | none =>
      rw [debit, Option.map_none] at step
      split at step <;> simp_all
    | some paid =>
      rw [debit, Option.map_some] at step
      split at step
      · contradiction
      rename_i room
      simp [Option.some.inj step, room, finishRecord, Option.map_eq_bind, Function.comp_def]
  · refine ⟨.call ⟨⟨id.toNat,args⟩, dir.cursorBanks, some dir.returns[id.toNat]⟩,
        dir.returns[id.toNat], ?_, ?_⟩
    · change ReleaseControl.directFrame dir none true (id::bs) = _
      simp [ReleaseControl.directFrame, one, inside, ReleaseControl.callMarker, mask, recordTail, guard]
    intro st
    simp [ReleaseControl.runAtom, ReleaseControl.runDirect, invokeRecord, recordArgs, recordState,
      ReleaseControl.callEffects, finishRecord, bind, Option.map_eq_bind, Option.bind_assoc,
      Function.comp_def]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
