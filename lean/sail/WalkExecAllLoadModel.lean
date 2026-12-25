import WalkExecAllConstantModel
import ExecPolicyLoadCompactCode
import RegScript.RVReaderCompact

/-! LOAD32 debits before reading a four-byte little-endian value.
  LOADCOMPACT first decodes a canonical CompactSize, whose value
  determines the fee. Both writes use an eight-byte big-endian word. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def load32Result (b : UInt8) (st : State) : Option State :=
  if st.remaining = 0 then none
  else if st.stream.length < 4 then none
  else writeValue {st with stream := st.stream.drop 4, remaining := st.remaining-1} b
    (ReleaseWords.word (VM.unsigned (st.stream.take 4).reverse))

def loadCompactResult (b : UInt8) (st : State) : Option State :=
  (VM.readCompact st.stream).bind fun (n, rest) =>
    let fee := PolicyOp.LoadCompact.fee n
    if st.remaining < fee then none
    else writeValue {st with stream := rest, remaining := st.remaining-fee} b (ReleaseWords.word n)

structure LoadEffects (effects : ReleaseControl.Effects State) : Prop where
  narrow : ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (st : State),
    b.toNat/16 = 11 → st.code = [] →
    effects.ordinary ords pos b [42] st = load32Result b st
  compact : ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (st : State),
    b.toNat/16 = 11 → st.code = [] →
    effects.ordinary ords pos b [43] st = loadCompactResult b st

theorem loadCompactSpan {bs rest : Bytes} {n : Nat} (parsed : VM.readCompact bs = some (n, rest)) :
    Wire.compactWidth n ≤ bs.length ∧ rest = bs.drop (Wire.compactWidth n) ∧ n < 2^64 := by
  cases bs with
  | nil => contradiction
  | cons tag tail =>
    obtain ⟨_, size, fits⟩ := RVReader.compact_bounds tag tail rest n parsed
    obtain ⟨width, suffix⟩ := Wire.CPolicyFrame.prefix_width tag tail rest n parsed
    refine ⟨size, ?_, fits⟩
    rw [width, Nat.add_comm 1, List.drop_succ_cons]
    exact suffix

private theorem storeWord (b : UInt8) (st : State) (n : Nat) (clean : st.code = []) :
    (do
      let (_, u) ← ReleaseMachine.write (b.toNat % 16) (ReleaseWords.word n) {st with code := []}
      guard u.code.isEmpty
      return u) = writeValue st b (ReleaseWords.word n) := by
  have same : {st with code := []} = st := by rw [← clean]
  exact (writeValue.store st b _ (by simp [ReleaseWords.word])).trans
    (congrArg (fun t => writeValue t b _) same)

theorem LoadEffects.storeNarrow (b : UInt8) (st : State) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        ReleaseMachine.debit 1
        let xs ← ReleaseMachine.takeStream 4
        ReleaseMachine.write (b.toNat % 16) (ReleaseWords.word (VM.unsigned xs.reverse)) :
          ReleaseMachine.Op Unit) {st with code := []}
      guard u.code.isEmpty
      return u) = load32Result b st := by
  simp only [load32Result, bind, StateT.bind, ReleaseMachine.debit]
  by_cases zero : st.remaining = 0
  · simp [zero]
  simp only [zero, show 1 ≤ st.remaining by omega, ↓reduceIte, Option.bind_some,
    ReleaseMachine.takeStream, Wire.span, List.length_take]
  by_cases short : st.stream.length < 4
  · simp [short, Nat.min_eq_right (Nat.le_of_lt short), Nat.ne_of_lt short]
  simp only [short, Nat.min_eq_left (Nat.le_of_not_lt short), ↓reduceIte]
  exact storeWord b {st with stream := st.stream.drop 4, remaining := st.remaining-1}
    (VM.unsigned (st.stream.take 4).reverse) clean

theorem LoadEffects.storeCompact (b : UInt8) (st : State) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let x ← ReleaseMachine.compactStream
        ReleaseMachine.debit (if x ≤ 4294967295 then 1 else 2)
        ReleaseMachine.write (b.toNat % 16) (ReleaseWords.word x.toNat) :
          ReleaseMachine.Op Unit) {st with code := []}
      guard u.code.isEmpty
      return u) = loadCompactResult b st := by
  simp only [loadCompactResult, bind, StateT.bind, ReleaseMachine.compactStream]
  cases parsed : VM.readCompact st.stream with
  | none => rfl
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    have value : n.toUInt64.toNat = n :=
      UInt64.toNat_ofNat_of_lt' (loadCompactSpan parsed).2.2
    have fee : (if n.toUInt64 ≤ 4294967295 then 1 else 2) = PolicyOp.LoadCompact.fee n := by
      simp only [UInt64.le_iff_toNat_le, value]
      change (if n ≤ 4294967295 then 1 else 2) = _
      unfold PolicyOp.LoadCompact.fee
      split <;> split <;> omega
    simp only [pure, Option.bind_some, fee, value, ReleaseMachine.debit]
    by_cases short : st.remaining < PolicyOp.LoadCompact.fee n
    · simp [short, Nat.not_le_of_lt short]
    simp only [short, Nat.le_of_not_lt short, ↓reduceIte, Option.bind_some]
    exact storeWord b {st with stream := rest, remaining := st.remaining-PolicyOp.LoadCompact.fee n}
      n clean

end

run_cmd auditExecution

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
