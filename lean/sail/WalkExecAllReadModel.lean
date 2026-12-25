import WalkExecAllConstantModel

/-! READ consumes a nonempty prefix of the stream and writes it to
  the selected register or bank. Its width fits in a single byte. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

def readResult (b width : UInt8) (st : State) : Option State :=
  if width.toNat = 0 ∨ st.stream.length < width.toNat then none
  else writeValue {st with stream := st.stream.drop width.toNat} b (st.stream.take width.toNat)

structure ReadEffects (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b width : UInt8) (st : State),
    b.toNat/16 = 0 → st.code = [] →
    effects.ordinary ords pos b [width] st = readResult b width st

theorem ReadEffects.store (b width : UInt8) (st : State) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let n := (← ReleaseMachine.codeByte).toNat
        guard (n > 0)
        ReleaseMachine.write (b.toNat % 16) (← ReleaseMachine.takeStream n) :
          ReleaseMachine.Op Unit) {st with code := [width]}
      guard u.code.isEmpty
      return u) = readResult b width st := by
  simp only [readResult, bind, StateT.bind, ReleaseMachine.codeByte, pure, Option.bind_some,
    guard, ReleaseMachine.takeStream, Wire.span, List.length_take]
  by_cases zero : width.toNat = 0
  · simp only [zero, Nat.lt_irrefl, true_or, ↓reduceIte]
    rfl
  simp only [show width.toNat > 0 by omega, zero, false_or, ↓reduceIte,
    StateT.pure, pure, Option.bind_some]
  by_cases short : st.stream.length < width.toNat
  · simp only [short, Nat.min_eq_right (Nat.le_of_lt short), Nat.ne_of_lt short, ↓reduceIte]
    rfl
  simp only [short, Nat.min_eq_left (Nat.le_of_not_lt short), ↓reduceIte]
  let next := {st with stream := st.stream.drop width.toNat}
  have same : {next with code := []} = next := by unfold next; rw [← clean]
  have fits : (st.stream.take width.toNat).length ≤ 520 := by
    rw [List.length_take]
    have := width.toNat_lt
    omega
  exact (writeValue.store next b _ fits).trans (congrArg (fun t => writeValue t b _) same)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
