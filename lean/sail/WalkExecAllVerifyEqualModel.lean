import WalkExecAllConstantModel
import RegScript.ReleaseEqualFields

/-! VERIFY_EQUAL compares a register with a selected value or an
  inline literal. Both operands must resolve before the debit. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseEqualFields (Right)

def verifyEqualRight (ord : Option Nat) (rhs : Right) (st : State) : Option Bytes :=
  match rhs with
  | .selected sel _ => SourceOp.value st.registers st.banks ord sel
  | .literal _ xs _ => some xs

def verifyEqualResult (ord : Option Nat) (b : UInt8) (rhs : Right) (st : State) :=
  (SourceOp.value st.registers st.banks ord (b.toNat%16).toUInt8).bind fun xs =>
    (verifyEqualRight ord rhs st).bind fun ys =>
      let cost := VM.units (max xs.length ys.length)
      if st.remaining < cost ∨ xs ≠ ys then none else some {st with remaining := st.remaining-cost}

structure VerifyEqualEffects (effects : ReleaseControl.Effects State) : Prop where
  checked : ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (rhs : Right) (st : State),
    b.toNat/16 = 12 → b ≠ 0xcf → st.code = [] →
    effects.ordinary ords pos b rhs.wire st = verifyEqualResult ords.head? b rhs st

theorem VerifyEqualEffects.run {effects : ReleaseControl.Effects State}
    (model : VerifyEqualEffects effects) (ords : List Nat) (pos : Nat) (b : UInt8)
    (args rest : Bytes) (st : State) (family : b.toNat/16 = 12) (assigned : b ≠ 0xcf)
    (read : ReleaseEqualFields.frame b (args++rest) = some (.op args rest)) (clean : st.code = []) :
    ∃ rhs : Right, args = rhs.wire ∧
      effects.ordinary ords pos b args st = verifyEqualResult ords.head? b rhs st := by
  rcases ReleaseEqualFields.scanned read with bad | ⟨rhs, _, shape, _⟩
  · contradiction
  have eq := (Wire.Frame.op.inj shape).1
  rw [eq]
  exact ⟨rhs, rfl, model.checked ords pos b rhs st family assigned clean⟩

private def afterTag (ord : Option Nat) (sel : UInt8)
    (k : Bytes → ReleaseMachine.Op Unit) : ReleaseMachine.Op Unit := do
  let ys ← if sel = 255 then do
    let n ← ReleaseMachine.codeByte
    if n.toNat < 127 then failure else ReleaseMachine.takeCode n.toNat
  else if sel.toNat ≥ 128 then ReleaseMachine.takeCode (sel.toNat-128)
  else ReleaseMachine.source ord sel
  k ys

private theorem readRight (ord : Option Nat) (rhs : Right) (st : State)
    (k : Bytes → ReleaseMachine.Op Unit) :
    (do
      let sel ← ReleaseMachine.codeByte
      afterTag ord sel k : ReleaseMachine.Op Unit) {st with code := rhs.wire} =
      (verifyEqualRight ord rhs st).bind fun ys => k ys {st with code := []} := by
  cases rhs with
  | selected sel small =>
    have ordinary : sel ≠ 255 := by intro eq; subst sel; contradiction
    simp [ReleaseEqualFields.Right.wire, bind, StateT.bind, ReleaseMachine.codeByte,
      afterTag, ordinary, Nat.not_le.mpr small, verifyEqualRight, SourceOp.value.release,
      Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
  | literal n xs width =>
    have take : Wire.span n.toNat xs = some (xs,[]) := by
      simpa using Wire.span_append xs [] n.toNat width
    by_cases short : n.toNat < 127
    · have cast : (128+n.toNat).toUInt8.toNat = 128+n.toNat :=
        UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
      have single : (128+n.toNat).toUInt8 ≠ 255 := by
        intro eq
        rw [eq] at cast
        simp at cast
        omega
      have high : (128+n.toNat).toUInt8.toNat ≥ 128 := by omega
      have size : (128+n.toNat).toUInt8.toNat-128 = n.toNat := by omega
      simp only [ReleaseEqualFields.Right.wire, short, bind, StateT.bind, ReleaseMachine.codeByte,
        afterTag, single, high, size, ReleaseMachine.takeCode, take, verifyEqualRight,
        pure, Option.bind_some, ↓reduceIte]
    simp [ReleaseEqualFields.Right.wire, short, bind, StateT.bind, ReleaseMachine.codeByte,
      afterTag, ReleaseMachine.takeCode, take, verifyEqualRight]

theorem VerifyEqualEffects.store (ord : Option Nat) (b : UInt8) (rhs : Right) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let xs ← ReleaseMachine.source ord (b.toNat%16).toUInt8
        let sel ← ReleaseMachine.codeByte
        afterTag ord sel fun ys => do
          ReleaseMachine.debit (VM.units (max xs.length ys.length))
          guard (xs == ys) : ReleaseMachine.Op Unit) {st with code := rhs.wire}
      guard u.code.isEmpty
      return u) = verifyEqualResult ord b rhs st := by
  simp only [bind, StateT.bind, SourceOp.value.release, verifyEqualResult]
  cases SourceOp.value st.registers st.banks ord (b.toNat%16).toUInt8 with
  | none => rfl
  | some xs =>
    have read := readRight ord rhs st fun ys => do
      ReleaseMachine.debit (VM.units (max xs.length ys.length))
      guard (xs == ys)
    simp only [bind, StateT.bind] at read
    simp only [Option.map_some, Option.bind_some, read]
    cases verifyEqualRight ord rhs st with
    | none => rfl
    | some ys =>
      by_cases enough : VM.units (max xs.length ys.length) ≤ st.remaining
      · have ok := Nat.not_lt.mpr enough
        by_cases eq : xs = ys
        · subst ys
          simp only [Option.bind_some, ReleaseMachine.debit, enough, ok, ↓reduceIte,
            beq_self_eq_true, guard, pure, StateT.pure, List.isEmpty_nil, ne_eq,
            not_true_eq_false, or_self]
          rw [← clean]
        simp [ReleaseMachine.debit, enough, eq, guard, failure, StateT.failure]
      simp [ReleaseMachine.debit, enough, Nat.lt_of_not_ge enough]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
