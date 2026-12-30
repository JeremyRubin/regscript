import WalkExecAllConstantModel

/-! EQUAL charges for the longer input. Dispatch covers BOOLAND and
  BOOLOR. Both reads precede any debit or write by the handler. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- EQUAL, BOOLAND and BOOLOR consume two packed selectors. -/
def PairPredicate (kind : UInt8) : Prop :=
  kind = 2 ∨ kind = 8 ∨ kind = 9

def pairCost (kind : UInt8) (xs ys : Bytes) : Nat :=
  if kind = 2 then VM.units (max xs.length ys.length) else 0

def pairBit (kind : UInt8) (xs ys : Bytes) : Bool :=
  if kind = 2 then xs == ys
  else if kind = 8 then ReleaseWords.truth xs && ReleaseWords.truth ys
  else ReleaseWords.truth xs || ReleaseWords.truth ys

def pairValue (kind : UInt8) (xs ys : Bytes) : Bytes :=
  ReleaseWords.predicate (pairBit kind xs ys)

theorem pairValue.length (kind : UInt8) (xs ys : Bytes) : (pairValue kind xs ys).length = 8 := by
  simp [pairValue, ReleaseWords.predicate, ReleaseWords.word]

def PairEffects (effects : ReleaseControl.Effects State) :=
  ∀ (ords : List Nat) (pos : Nat) (b kind l r : UInt8) (st : State),
    b.toNat / 16 = 11 → PairPredicate kind → st.code = [] →
    effects.ordinary ords pos b [kind,l,r] st =
      (SourceOp.value st.registers st.banks ords.head? l).bind fun xs =>
      (SourceOp.value st.registers st.banks ords.head? r).bind fun ys =>
        pricedWrite st b (pairValue kind xs ys) (pairCost kind xs ys)

theorem readSelector (ord : Option Nat) (st : State) (sel : UInt8) (rest : Bytes) :
    ReleaseWords.operand (ReleaseMachine.effects ord) {st with code := sel::rest} =
      (SourceOp.value st.registers st.banks ord sel).map fun xs => (xs, {st with code := rest}) :=
  SourceOp.value.release {st with code := rest} ord sel

theorem PairEffects.store (ords : List Nat) (b kind l r : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let xs ← ReleaseWords.operand (ReleaseMachine.effects ords.head?)
        let ys ← ReleaseWords.operand (ReleaseMachine.effects ords.head?)
        if kind = 2 then ReleaseMachine.debit (pairCost kind xs ys)
        ReleaseMachine.write (b.toNat % 16) (pairValue kind xs ys) :
          ReleaseMachine.Op Unit) {st with code := [l,r]}
      guard u.code.isEmpty
      return u) =
      (SourceOp.value st.registers st.banks ords.head? l).bind fun xs =>
      (SourceOp.value st.registers st.banks ords.head? r).bind fun ys =>
        pricedWrite st b (pairValue kind xs ys) (pairCost kind xs ys) := by
  simp only [bind, StateT.bind, readSelector]
  cases SourceOp.value st.registers st.banks ords.head? l with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, readSelector]
    cases SourceOp.value st.registers st.banks ords.head? r with
    | none => rfl
    | some ys =>
      have fits : (pairValue kind xs ys).length ≤ 520 := by rw [pairValue.length]; decide
      by_cases eq : kind = 2
      · subst kind
        simp only [Option.map_some, Option.bind_some, ↓reduceIte, StateT.bind, ReleaseMachine.debit,
          pricedWrite, fits]
        split
        · let charged := {st with remaining := st.remaining - pairCost 2 xs ys}
          have same : {charged with code := []} = charged := by unfold charged; rw [← clean]
          exact (writeValue.store charged b _ fits).trans
            (congrArg (fun t => writeValue t b (pairValue 2 xs ys)) same)
        rfl
      simp only [Option.map_some, Option.bind_some, pairCost, eq, ↓reduceIte, pricedWrite,
        fits, Nat.zero_le, Nat.sub_zero]
      exact (writeValue.store st b _ fits).trans
        (congrArg (fun t => writeValue t b (pairValue kind xs ys)) (show {st with code := []} = st by rw [← clean]))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
