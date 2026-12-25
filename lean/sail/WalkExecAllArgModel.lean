import WalkExecAllLoadModel

/-! ARG decodes a CompactSize from the input stream, charges for
  the requested span, then writes it. Empty arguments are valid. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def argResult (b : UInt8) (st : State) : Option State :=
  (VM.readCompact st.stream).bind fun (n, rest) =>
    if 520 < n ∨ st.remaining < VM.units n then none
    else if rest.length < n then none
    else writeValue {st with stream := rest.drop n, remaining := st.remaining-VM.units n} b
      (rest.take n)

structure ArgEffects (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (st : State),
    b.toNat/16 = 11 → st.code = [] →
    effects.ordinary ords pos b [1] st = argResult b st

theorem ArgEffects.store (b : UInt8) (st : State) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let n := (← ReleaseMachine.compactStream).toNat
        guard (n ≤ 520)
        ReleaseMachine.debit (VM.units n)
        ReleaseMachine.write (b.toNat % 16) (← ReleaseMachine.takeStream n) :
          ReleaseMachine.Op Unit) {st with code := []}
      guard u.code.isEmpty
      return u) = argResult b st := by
  simp only [argResult, bind, StateT.bind, ReleaseMachine.compactStream]
  cases parsed : VM.readCompact st.stream with
  | none => rfl
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    have value : n.toUInt64.toNat = n :=
      UInt64.toNat_ofNat_of_lt' (loadCompactSpan parsed).2.2
    simp only [pure, Option.bind_some, value, guard]
    by_cases size : 520 < n
    · simp only [size, Nat.not_le_of_lt size, true_or, ↓reduceIte]
      rfl
    simp only [size, Nat.le_of_not_lt size, ↓reduceIte, false_or, StateT.pure, pure, Option.bind_some,
      ReleaseMachine.debit]
    by_cases short : st.remaining < VM.units n
    · simp [short, Nat.not_le_of_lt short]
    simp only [short, Nat.le_of_not_lt short, ↓reduceIte, Option.bind_some,
      ReleaseMachine.takeStream, Wire.span, List.length_take]
    by_cases missing : rest.length < n
    · simp [missing, Nat.min_eq_right (Nat.le_of_lt missing), Nat.ne_of_lt missing]
    simp only [missing, Nat.min_eq_left (Nat.le_of_not_lt missing), ↓reduceIte]
    let paid := {st with stream := rest.drop n, remaining := st.remaining-VM.units n}
    have same : {paid with code := []} = paid := by unfold paid; rw [← clean]
    have bound : (rest.take n).length ≤ 520 := by rw [List.length_take]; omega
    exact (writeValue.store paid b _ bound).trans (congrArg (fun t => writeValue t b _) same)

end

run_cmd auditExecution

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
