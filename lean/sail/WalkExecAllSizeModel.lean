import WalkExecAllConstantModel

/-! SIZE writes the complete decoded program length for selector 15.
  Every other selector must resolve a source. Neither arm charges for its bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def SizeEffects (effects : ReleaseControl.Effects State) (programLength : Nat) :=
  ∀ (ords : List Nat) (pos : Nat) (b sel : UInt8) (st : State),
    b.toNat / 16 = 11 → st.code = [] →
    effects.ordinary ords pos b [11,sel] st =
      if sel = 15 then writeValue st b (ReleaseWords.word programLength)
      else (SourceOp.value st.registers st.banks ords.head? sel).bind fun xs =>
        writeValue st b (ReleaseWords.word xs.length)

theorem SizeEffects.store (programLength : Nat) (ords : List Nat) (b sel : UInt8)
    (st : State) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let n ← if sel = 15 then pure programLength else do
          pure (← ReleaseMachine.source ords.head? sel).length
        ReleaseMachine.write (b.toNat % 16) (ReleaseWords.word n) :
          ReleaseMachine.Op Unit) {st with code := []}
      guard u.code.isEmpty
      return u) =
      if sel = 15 then writeValue st b (ReleaseWords.word programLength)
      else (SourceOp.value st.registers st.banks ords.head? sel).bind fun xs =>
        writeValue st b (ReleaseWords.word xs.length) := by
  have same : {st with code := []} = st := by rw [← clean]
  have write (n : Nat) := (writeValue.store st b (ReleaseWords.word n)
    (by simp [ReleaseWords.word])).trans (congrArg (fun t =>
      writeValue t b (ReleaseWords.word n)) same)
  split
  · exact write programLength
  simp only [bind, StateT.bind, SourceOp.value.release]
  cases SourceOp.value st.registers st.banks ords.head? sel with
  | none => rfl
  | some xs => exact write xs.length

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
