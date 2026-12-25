import WalkExecAllPairModel

/-! PACKCOMPACT and PACK encode one eight-byte word. UNPACK
  checks the source representation and produces eight bytes.
  Only a successful conversion debits the one or two units. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def packFee (n : Nat) := 1 + (if 8 < n then 1 else 0)

def packWrite (st : State) (b : UInt8) (out : Bytes) (n : Nat) : Option State :=
  if st.remaining < packFee n then none
  else writeValue {st with remaining := st.remaining-packFee n} b out

def packCompactResult (ord : Option Nat) (b sel : UInt8) (st : State) : Option State :=
  (SourceOp.value st.registers st.banks ord sel).bind fun xs =>
    if xs.length ≠ 8 then none
    else
      let out := ReleaseWords.compact (VM.unsigned xs).toUInt64
      packWrite st b out out.length

def unpackResult (ord : Option Nat) (b sel format : UInt8) (st : State) : Option State :=
  (SourceOp.value st.registers st.banks ord sel).bind fun xs =>
    (ReleaseWords.unpack format xs).bind fun x =>
      packWrite st b (ReleaseWords.word x.toNat) xs.length

def packResult (ord : Option Nat) (b sel format : UInt8) (st : State) : Option State :=
  (SourceOp.value st.registers st.banks ord sel).bind fun xs =>
    if xs.length ≠ 8 then none
    else (ReleaseWords.pack format (VM.unsigned xs).toUInt64).bind fun out =>
      packWrite st b out out.length

structure PackEffects (effects : ReleaseControl.Effects State) : Prop where
  compact : ∀ (ords : List Nat) (pos : Nat) (b sel : UInt8) (st : State),
    b.toNat/16 = 11 → st.code = [] →
    effects.ordinary ords pos b [44,sel] st = packCompactResult ords.head? b sel st
  unpack : ∀ (ords : List Nat) (pos : Nat) (b sel format : UInt8) (st : State),
    b.toNat/16 = 11 → st.code = [] →
    effects.ordinary ords pos b [45,sel,format] st = unpackResult ords.head? b sel format st
  pack : ∀ (ords : List Nat) (pos : Nat) (b sel format : UInt8) (st : State),
    b.toNat/16 = 11 → st.code = [] →
    effects.ordinary ords pos b [46,sel,format] st = packResult ords.head? b sel format st

theorem packFee.units {n : Nat} (bound : n ≤ 9) : VM.units (max 8 n) = packFee n := by
  unfold VM.units packFee
  split <;> omega

theorem packFee.compact (x : UInt64) :
    0 < (ReleaseWords.compact x).length ∧ (ReleaseWords.compact x).length ≤ 9 ∧
      VM.units (ReleaseWords.compact x).length = packFee (ReleaseWords.compact x).length := by
  simp only [ReleaseWords.compact, apply_ite List.length, List.length_cons,
    List.length_nil, List.length_reverse, ReleaseWords.word, VM.bigEndian_length]
  split
  · decide
  split
  · decide
  split <;> decide

private theorem magnitudeBounds (k n : Nat) (bound : n < 256^k) :
    (ReleaseWords.magnitudeLE n).length ≤ k ∧
      ∀ neg, (PolicyNumber.encodeMagnitude n neg).length ≤ k+1 := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at bound; omega
    simp [this, ReleaseWords.magnitudeLE.eq_def, PolicyNumber.encodeMagnitude.eq_def]
  | succ k ih =>
    obtain ⟨unsigned, signed⟩ := ih (n/256) (by rw [Nat.pow_succ] at bound; omega)
    constructor
    · rw [ReleaseWords.magnitudeLE.eq_def]
      split <;> simp only [List.length_nil, List.length_cons] <;> omega
    intro neg
    have := signed neg
    rw [PolicyNumber.encodeMagnitude.eq_def]
    simp only [apply_ite List.length, List.length_nil, List.length_cons]
    split
    · omega
    split <;> omega

theorem packBound {format : UInt8} {x : UInt64} {out : Bytes}
    (ok : ReleaseWords.pack format x = some out) : out.length ≤ 9 := by
  have unsigned := (magnitudeBounds 8 _ x.toNat_lt).1
  have signed := (magnitudeBounds 8 _ (VM.CPolicyEncode.magnitude x).toNat_lt).2
  unfold ReleaseWords.pack at ok
  split at ok <;> cases ok
  · unfold VM.CPolicyEncode.encodeBits
    split
    · decide
    rw [← VM.CPolicyEncode.chunks_eq]
    exact signed _
  · omega
  rw [List.length_reverse]
  omega

theorem unpackBound {format : UInt8} {xs : Bytes} {x : UInt64}
    (ok : ReleaseWords.unpack format xs = some x) : xs.length ≤ 9 := by
  by_cases small : xs.length ≤ 9
  · exact small
  unfold ReleaseWords.unpack at ok
  split at ok <;> simp [VM.CPolicyWord.decodeBits, small, show ¬xs.length ≤ 8 by omega,
    guard, failure, Alternative.failure] at ok

end

run_cmd auditExecution

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
