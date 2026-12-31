import WalkExecAllPackModel

/-! The operand read precedes the format byte and conversion.
  Invalid widths and encodings return before the shared write. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem packWrite.store (st : State) (b : UInt8) (out : Bytes) (n : Nat)
    (clean : st.code = []) (fits : out.length ≤ 9) :
    (do
      let (_, u) ← (do
        ReleaseMachine.debit (packFee n)
        ReleaseMachine.write (b.toNat % 16) out : ReleaseMachine.Op Unit) {st with code := []}
      guard u.code.isEmpty
      return u) = packWrite st b out n := by
  simp only [packWrite, bind, StateT.bind, ReleaseMachine.debit]
  by_cases short : st.remaining < packFee n
  · simp [short, Nat.not_le_of_lt short]
  simp only [short, Nat.le_of_not_lt short, ↓reduceIte]
  let paid := {st with remaining := st.remaining-packFee n}
  have same : {paid with code := []} = paid := by unfold paid; rw [← clean]
  exact (writeValue.store paid b out (by omega)).trans
    (congrArg (fun t => writeValue t b out) same)

private theorem liftOption {α : Type} (v : Option α) (s : State) :
    (liftM v : ReleaseMachine.Op α) s = v.map fun x => (x, s) := by
  cases v <;> rfl

theorem PackEffects.storeCompact (ord : Option Nat) (b sel : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← ReleaseWords.boundary (ReleaseMachine.effects ord) 44 (b.toNat%16)
        {st with code := [sel]}
      guard u.code.isEmpty
      return u) = packCompactResult ord b sel st := by
  simp only [ReleaseWords.boundary, packCompactResult, bind, StateT.bind, readSelector]
  cases SourceOp.value st.registers st.banks ord sel with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, guard]
    by_cases valid : xs.length = 8
    · have ⟨_, fits, cost⟩ := packFee.compact (VM.unsigned xs.reverse).toUInt64
      simp only [valid, ne_eq, not_true, ↓reduceIte, StateT.pure, pure, Option.bind_some, cost]
      exact packWrite.store st b _ _ clean fits
    simp only [valid, ne_eq, not_false_eq_true, ↓reduceIte]
    rfl

theorem PackEffects.storeUnpack (ord : Option Nat) (b sel format : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← ReleaseWords.boundary (ReleaseMachine.effects ord) 45 (b.toNat%16)
        {st with code := [sel,format]}
      guard u.code.isEmpty
      return u) = unpackResult ord b sel format st := by
  simp only [ReleaseWords.boundary, unpackResult, bind, StateT.bind, readSelector]
  cases SourceOp.value st.registers st.banks ord sel with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, ReleaseMachine.effects,
      ReleaseMachine.codeByte, pure, liftOption]
    cases ok : ReleaseWords.unpack format xs with
    | none => rfl
    | some x =>
      rw [packFee.units (unpackBound ok)]
      exact packWrite.store st b (ReleaseWords.word x.toNat) xs.length clean
        (by simp [ReleaseWords.word])

theorem PackEffects.storePack (ord : Option Nat) (b sel format : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← ReleaseWords.boundary (ReleaseMachine.effects ord) 46 (b.toNat%16)
        {st with code := [sel,format]}
      guard u.code.isEmpty
      return u) = packResult ord b sel format st := by
  simp only [ReleaseWords.boundary, packResult, bind, StateT.bind, readSelector]
  cases SourceOp.value st.registers st.banks ord sel with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, ReleaseMachine.effects,
      ReleaseMachine.codeByte, pure, guard]
    by_cases valid : xs.length = 8
    · simp only [valid, ne_eq, not_true, ↓reduceIte, StateT.pure, pure, Option.bind_some,
        liftOption]
      cases ok : ReleaseWords.pack format (VM.unsigned xs.reverse).toUInt64 with
      | none => rfl
      | some out =>
        have fits := packBound ok
        simp only [Option.map_some, Option.bind_some, packFee.units fits]
        exact packWrite.store st b out out.length clean fits
    simp only [valid, ne_eq, not_false_eq_true, ↓reduceIte]
    rfl

end

run_cmd auditExecution

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
