import RegScript.HostLeaf
import RegScript.Signed

namespace RegScript.Host

/-- For every committed public key hash and every witness stream on an
authenticated positive-depth path, characterize normal acceptance by the
concrete HASH160, transaction signature hash, BIP340 check, and exact debit. -/
theorem signedInput_iff (tx : Tx) (idx : UInt32) (input : Input)
    (digest stream siblings : Bytes) (payload : Option Bytes) (remaining : Nat)
    (hi : tx.inputs[idx.toNat]? = some input) (hlen : digest.length = 20)
    (hd : siblings ≠ [] ∧ siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 (encodeKeyHashSignature digest)))
    (hw : witnessSize (leafWitness (encodeKeyHashSignature digest) stream siblings payload) ≤ 4000000) :
    checkInput tx idx (leafWitness (encodeKeyHashSignature digest) stream siblings payload) = some (.register (.normal remaining)) ↔
      stream.length = 96 ∧
      571 + witnessSize (leafWitness (encodeKeyHashSignature digest) stream siblings payload) = remaining + 91 ∧
      Hash.ripemd160 (Hash.sha256 (stream.take 32)) = digest ∧
      ∃ msg, sighash Hash.sha256 tx idx (leafHash Hash.sha256 (encodeKeyHashSignature digest))
        (payload.map (fun data => 0x50 :: data)) 0xffffffff 0 = some msg ∧
        VM.Schnorr.verify Hash.sha256 (.named 0) (stream.take 32) (stream.drop 32) msg = true := by
  rw [checkInput_eq_leaf tx idx input (encodeKeyHashSignature digest) stream siblings payload hi hd hc, if_pos hw]
  generalize heval : VM.evalLeaf _ _ _ _ = res
  have hf := VM.signed_iff (leafContext tx input idx (encodeKeyHashSignature digest) payload)
    digest stream hlen (571 + witnessSize (leafWitness (encodeKeyHashSignature digest) stream siblings payload)) remaining
  rw [heval] at hf
  have hmsg : ∀ msg, sighash Hash.sha256 tx idx (leafHash Hash.sha256 (encodeKeyHashSignature digest))
      (payload.map (fun data => 0x50 :: data)) 0xffffffff 0 = some msg → msg.length = 32 := by
    intro msg hm
    simp [sighash, hi, guard, tagged] at hm
    rw [← hm]
    simp
  cases res <;> simp_all [leafContext] <;> grind

/-- Every way this positive-depth spend can succeed requires its matching
witness. The normal exit spends exactly 91 units, covered by the allowance. -/
theorem signedInput_accepts_iff (tx : Tx) (idx : UInt32) (input : Input)
    (digest stream siblings : Bytes) (payload : Option Bytes)
    (hi : tx.inputs[idx.toNat]? = some input) (hlen : digest.length = 20)
    (hd : siblings ≠ [] ∧ siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 (encodeKeyHashSignature digest)))
    (hw : witnessSize (leafWitness (encodeKeyHashSignature digest) stream siblings payload) ≤ 4000000) :
    (checkInput tx idx (leafWitness (encodeKeyHashSignature digest) stream siblings payload)).isSome ↔
      stream.length = 96 ∧ Hash.ripemd160 (Hash.sha256 (stream.take 32)) = digest ∧
      ∃ msg, sighash Hash.sha256 tx idx (leafHash Hash.sha256 (encodeKeyHashSignature digest))
        (payload.map (fun data => 0x50 :: data)) 0xffffffff 0 = some msg ∧
        VM.Schnorr.verify Hash.sha256 (.named 0) (stream.take 32) (stream.drop 32) msg = true := by
  let w := leafWitness (encodeKeyHashSignature digest) stream siblings payload
  let normal := signedInput_iff tx idx input digest stream siblings payload
  have normalOnly : (checkInput tx idx w).isSome ↔
      ∃ rem, checkInput tx idx w = some (.register (.normal rem)) := by
    unfold w
    rw [checkInput_eq_leaf tx idx input (encodeKeyHashSignature digest) stream siblings payload hi hd hc, if_pos hw]
    have hn := VM.signed_ne_marker
      (leafContext tx input idx (encodeKeyHashSignature digest) payload)
      digest stream hlen (571 + witnessSize w)
    cases h : VM.evalLeaf (leafContext tx input idx (encodeKeyHashSignature digest) payload)
        (encodeKeyHashSignature digest) stream (571 + witnessSize w) with
    | none => simp
    | some r =>
      cases r with
      | marker => exact False.elim (hn h)
      | normal rem => simp
  rw [normalOnly]
  constructor
  · rintro ⟨rem, h⟩
    obtain ⟨hstream, _, hhash, hsig⟩ := (normal rem hi hlen hd hc hw).mp h
    exact ⟨hstream, hhash, hsig⟩
  · rintro ⟨hstream, hhash, hsig⟩
    refine ⟨480 + witnessSize w, (normal _ hi hlen hd hc hw).mpr ⟨hstream, ?_, hhash, hsig⟩⟩
    dsimp [w]
    omega

end RegScript.Host
