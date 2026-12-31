import WalkExecAllConstantModel
import RegScript.CPolicyBytes

/-! The packed dispatch debit covers the byte operation. Unary
  operations consume one selector. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open VM.CPolicyBytes

def ByteEffects (effects : ReleaseControl.Effects State) :=
  ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (kind : Kind) (l r : UInt8) (st : State),
    b.toNat / 16 = 11 → st.code = [] →
    (∀ sel value, SourceOp.value st.registers st.banks ords.head? sel = some value →
      value.length ≤ 520) →
    effects.ordinary ords pos b (VM.CPolicyBytes.args kind l r) st =
      (SourceOp.value st.registers st.banks ords.head? l).bind fun xs =>
      (if kind.binary then SourceOp.value st.registers st.banks ords.head? r else some []).bind fun ys =>
        writeValue st b (kind.output xs ys)

private theorem readByteSource (ord : Option Nat) (st : State) (sel : UInt8) (rest : Bytes) :
    ReleaseWords.operand (ReleaseMachine.effects ord) {st with code := sel::rest} =
      (SourceOp.value st.registers st.banks ord sel).map fun xs => (xs, {st with code := rest}) :=
  SourceOp.value.release {st with code := rest} ord sel

private theorem storeBytes (st : State) (b : UInt8) (kind : Kind) (xs ys : Bytes)
    (clean : st.code = []) (left : xs.length ≤ 520) (right : ys.length ≤ 520) :
    (do
      let (_, u) ← ReleaseMachine.write (b.toNat % 16) (kind.output xs ys) {st with code := []}
      guard u.code.isEmpty
      return u) =
        writeValue st b (kind.output xs ys) := by
  have fits : (kind.output xs ys).length ≤ 520 := by
    rw [output_length]
    split <;> omega
  have same : {st with code := []} = st := by rw [← clean]
  exact (writeValue.store st b _ fits).trans
    (congrArg (fun t => writeValue t b (kind.output xs ys)) same)

theorem ByteEffects.store (ords : List Nat) (b : UInt8) (kind : Kind) (l r : UInt8) (st : State)
    (clean : st.code = [])
    (bound : ∀ sel value, SourceOp.value st.registers st.banks ords.head? sel = some value →
      value.length ≤ 520) :
    (do
      let (_, u) ← (do
        let xs ← ReleaseWords.operand (ReleaseMachine.effects ords.head?)
        let ys ← if kind.binary then ReleaseWords.operand (ReleaseMachine.effects ords.head?)
          else pure []
        ReleaseMachine.write (b.toNat % 16) (kind.output xs ys) :
          ReleaseMachine.Op Unit) {st with code := if kind.binary then [l,r] else [l]}
      guard u.code.isEmpty
      return u) =
      (SourceOp.value st.registers st.banks ords.head? l).bind fun xs =>
      (if kind.binary then SourceOp.value st.registers st.banks ords.head? r else some []).bind fun ys =>
        writeValue st b (kind.output xs ys) := by
  cases binary : kind.binary <;> simp only [Bool.false_eq_true, ↓reduceIte, bind, StateT.bind,
    readByteSource]
  · cases first : SourceOp.value st.registers st.banks ords.head? l with
    | none => rfl
    | some xs => exact storeBytes st b kind xs [] clean (bound _ _ first) (by decide)
  cases first : SourceOp.value st.registers st.banks ords.head? l with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, readByteSource]
    cases second : SourceOp.value st.registers st.banks ords.head? r with
    | none => rfl
    | some ys => exact storeBytes st b kind xs ys clean (bound _ _ first) (bound _ _ second)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
