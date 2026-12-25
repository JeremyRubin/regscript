import ExecPolicyArithResultCode
import WalkExecAllConstantModel

/-! ADD, SUB, NUMEQUAL and LT read two numbers in order and
  write an eight-byte result without a further debit. A selector may
  resolve to bytes that are invalid as a numeric operand. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem PolicyOp.Arith.result.length (kind : UInt8) (x y : UInt64) :
    (PolicyOp.Arith.result kind x y).length = 8 := by
  unfold PolicyOp.Arith.result
  repeat' first | split | simp [ReleaseWords.predicate, ReleaseWords.word]

namespace WalkBatch.Preflight.Replay

def number (st : State) (ord : Option Nat) (sel : UInt8) : Option UInt64 :=
  (SourceOp.value st.registers st.banks ord sel).bind (ReleaseWords.numeric sel)

def ArithEffects (effects : ReleaseControl.Effects State) :=
  ∀ (ords : List Nat) (pos : Nat) (b kind l r : UInt8) (st : State),
    b.toNat / 16 = 11 → PolicyOp.Arith.Simple kind → st.code = [] →
    effects.ordinary ords pos b [kind,l,r] st =
      (number st ords.head? l).bind fun x =>
      (number st ords.head? r).bind fun y =>
        pricedWrite st b (PolicyOp.Arith.result kind x y) 0

theorem number.read (st : State) (ord : Option Nat) (sel : UInt8) (rest : Bytes) :
    ReleaseWords.readNumber (ReleaseMachine.effects ord) {st with code := sel::rest} =
      (number st ord sel).map fun x => (x, {st with code := rest}) := by
  simp only [ReleaseWords.readNumber, bind, StateT.bind, ReleaseMachine.effects,
    ReleaseMachine.codeByte, pure, Option.bind_some, SourceOp.value.release, number]
  cases SourceOp.value st.registers st.banks ord sel with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some]
    cases ReleaseWords.numeric sel xs <;> rfl

theorem ArithEffects.store (ords : List Nat) (b kind l r : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let x ← ReleaseWords.readNumber (ReleaseMachine.effects ords.head?)
        let y ← ReleaseWords.readNumber (ReleaseMachine.effects ords.head?)
        ReleaseMachine.write (b.toNat % 16) (PolicyOp.Arith.result kind x y) :
          ReleaseMachine.Op Unit) {st with code := [l,r]}
      guard u.code.isEmpty
      return u) =
      (number st ords.head? l).bind fun x =>
      (number st ords.head? r).bind fun y =>
        pricedWrite st b (PolicyOp.Arith.result kind x y) 0 := by
  simp only [bind, StateT.bind, number.read]
  cases number st ords.head? l with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.bind_some, number.read]
    cases number st ords.head? r with
    | none => rfl
    | some y =>
      have fits : (PolicyOp.Arith.result kind x y).length ≤ 520 := by
        rw [PolicyOp.Arith.result.length]
        decide
      have same : {st with code := []} = st := by rw [← clean]
      simp only [Option.map_some, Option.bind_some, pricedWrite, fits, Nat.zero_le, ↓reduceIte,
        Nat.sub_zero]
      exact (writeValue.store st b _ fits).trans
        (congrArg (fun t => writeValue t b (PolicyOp.Arith.result kind x y)) same)

end WalkBatch.Preflight.Replay

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
