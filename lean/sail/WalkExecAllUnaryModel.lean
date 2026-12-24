import WalkExecAllConstantModel

/-! TRUTH and NOT resolve a source, charge for its length and write an
  eight-byte predicate through the same register or bank writer as constants. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def unaryValue (kind : UInt8) (xs : Bytes) : Bytes :=
  ReleaseWords.predicate (if kind = 10 then !ReleaseWords.truth xs else ReleaseWords.truth xs)

theorem unaryValue.length (kind : UInt8) (xs : Bytes) : (unaryValue kind xs).length = 8 := by
  simp [unaryValue, ReleaseWords.predicate, ReleaseWords.word]

def UnaryEffects (effects : ReleaseControl.Effects State) :=
  ∀ (ords : List Nat) (pos : Nat) (b kind sel : UInt8) (st : State),
    b.toNat / 16 = 11 → (kind = 3 ∨ kind = 10) → st.code = [] →
    effects.ordinary ords pos b [kind,sel] st =
      (SourceOp.value st.registers st.banks ords.head? sel).bind fun xs =>
        pricedWrite st b (unaryValue kind xs) (VM.units xs.length)

theorem unaryValue.store (ords : List Nat) (b kind sel : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let xs ← ReleaseMachine.source ords.head? sel
        ReleaseMachine.debit (VM.units xs.length)
        ReleaseMachine.write (b.toNat % 16) (unaryValue kind xs) :
          ReleaseMachine.Op Unit) {st with code := []}
      guard u.code.isEmpty
      return u) =
      (SourceOp.value st.registers st.banks ords.head? sel).bind fun xs =>
        pricedWrite st b (unaryValue kind xs) (VM.units xs.length) := by
  simp only [bind, StateT.bind, SourceOp.value.release]
  cases SourceOp.value st.registers st.banks ords.head? sel with
  | none => rfl
  | some xs =>
    have fits : (unaryValue kind xs).length ≤ 520 := by rw [unaryValue.length]; decide
    simp only [Option.map_some, Option.bind_some, ReleaseMachine.debit, pricedWrite, fits, ↓reduceIte]
    split
    · let charged := {st with remaining := st.remaining - VM.units xs.length}
      have same : {charged with code := []} = charged := by unfold charged; rw [← clean]
      exact (writeValue.store charged b _ fits).trans
        (congrArg (fun t => writeValue t b (unaryValue kind xs)) same)
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
