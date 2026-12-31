import WalkExecAllConstantModel

/-! NOT resolves a source and writes an
  eight-byte predicate through the same register or bank writer as constants. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def notValue (xs : Bytes) : Bytes :=
  ReleaseWords.predicate (!ReleaseWords.truth xs)

theorem notValue.length (xs : Bytes) : (notValue xs).length = 8 := by
  simp [notValue, ReleaseWords.predicate, ReleaseWords.word]

def NotEffects (effects : ReleaseControl.Effects State) :=
  ∀ (ords : List Nat) (pos : Nat) (b sel : UInt8) (st : State),
    b.toNat / 16 = 11 → st.code = [] →
    effects.ordinary ords pos b [10,sel] st =
      (SourceOp.value st.registers st.banks ords.head? sel).bind fun xs =>
        pricedWrite st b (notValue xs) 0

theorem notValue.store (ords : List Nat) (b sel : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let xs ← ReleaseMachine.source ords.head? sel
        ReleaseMachine.write (b.toNat % 16) (notValue xs) :
          ReleaseMachine.Op Unit) {st with code := []}
      guard u.code.isEmpty
      return u) =
      (SourceOp.value st.registers st.banks ords.head? sel).bind fun xs =>
        pricedWrite st b (notValue xs) 0 := by
  simp only [bind, StateT.bind, SourceOp.value.release]
  cases SourceOp.value st.registers st.banks ords.head? sel with
  | none => rfl
  | some xs =>
    have fits : (notValue xs).length ≤ 520 := by rw [notValue.length]; decide
    simp only [Option.map_some, Option.bind_some, pricedWrite, fits, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero]
    exact (writeValue.store st b _ fits).trans
      (congrArg (fun t => writeValue t b (notValue xs)) (show {st with code := []} = st by rw [← clean]))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
