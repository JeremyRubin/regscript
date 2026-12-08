import RegScript.Concrete
import RegScript.Signed

namespace RegScript.Host

/-- The annex argument contains the bytes after the annex tag. -/
def signedWitness (digest stream siblings : Bytes) (payload : Option Bytes) : List Bytes :=
  [stream, encodeKeyHashSignature digest, 0xe9 :: siblings] ++
    (payload.map (fun data => 0x50 :: data)).toList

private theorem rootLength (siblings program : Bytes) :
    (merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 program)).length = 32 := by
  unfold merkleRoot
  generalize List.range (siblings.length / 32) = indices
  suffices ∀ (root suffix : Bytes), root.length = 32 →
      ((indices.foldl (fun (rs : Bytes × Bytes) _ =>
        let x := rs.2.take 32
        (tagged Hash.sha256 "TapBranch" (if rs.1 < x then rs.1 ++ x else x ++ rs.1),
          rs.2.drop 32)) (root, suffix)).1).length = 32 by
    exact this _ _ (by simp [leafHash, tagged])
  induction indices with
  | nil => simp
  | cons _ rest ih =>
    intro root suffix _
    apply ih
    simp [tagged]

/-- The concrete leaf environment binds SIGHASH to this transaction, leaf and annex. -/
def signedContext (tx : Tx) (input : Input) (idx : UInt32) (program : Bytes)
    (payload : Option Bytes) : VM.Context := {
  sha256 := Hash.sha256, sha1 := Hash.sha1, ripemd160 := Hash.ripemd160
  schnorr := VM.Schnorr.verify Hash.sha256
  sighash := sighash Hash.sha256 tx idx (leafHash Hash.sha256 program)
    (payload.map (fun data => 0x50 :: data))
  lockTime := tx.lockTime, sequence := input.sequence, version := tx.version.toNat }

private theorem prepareSigned (tx : Tx) (idx : UInt32) (input : Input)
    (digest stream siblings : Bytes) (payload : Option Bytes)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hd : siblings ≠ [] ∧ siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 (encodeKeyHashSignature digest)))
    (hw : witnessSize (signedWitness digest stream siblings payload) ≤ 4000000) :
    prepare crypto tx idx (signedWitness digest stream siblings payload) =
      some (.leaf (signedContext tx input idx (encodeKeyHashSignature digest) payload)
        (encodeKeyHashSignature digest) stream
        (571 + witnessSize (signedWitness digest stream siblings payload))) := by
  rcases hd with ⟨hne, hmultiple, hdepth⟩
  have hz : siblings.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  cases payload <;> simp [signedWitness] at hw <;>
    simp [signedWitness, prepare, hi, crypto, signedContext, hc, hmultiple, hdepth,
      rootLength, hz, guard, hw]

/-- Fix an authenticated positive-depth path. The host runs the signed leaf
with its witness-funded budget and rejects oversized envelopes before execution. -/
theorem checkSignedInput_eq_leaf (tx : Tx) (idx : UInt32) (input : Input)
    (digest stream siblings : Bytes) (payload : Option Bytes)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hd : siblings ≠ [] ∧ siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 (encodeKeyHashSignature digest))) :
    let witness := signedWitness digest stream siblings payload
    let program := encodeKeyHashSignature digest
    checkInput tx idx witness =
      if witnessSize witness ≤ 4000000 then
        (VM.evalLeaf (signedContext tx input idx program payload) program stream
          (571 + witnessSize witness)).map Result.register
      else none := by
  dsimp only
  by_cases hw : witnessSize (signedWitness digest stream siblings payload) ≤ 4000000
  · rw [if_pos hw, checkInput, validate,
      prepareSigned tx idx input digest stream siblings payload hi hd hc hw]
    simp only [bind, Option.bind, pure]
    cases VM.evalLeaf (signedContext tx input idx (encodeKeyHashSignature digest) payload)
      (encodeKeyHashSignature digest) stream
      (571 + witnessSize (signedWitness digest stream siblings payload)) <;> rfl
  · simp [checkInput, validate, prepare, hi, hw, guard, failure, Alternative.failure]

/-- For every committed public key hash and every witness stream on an
authenticated positive-depth path, characterize normal acceptance by the
concrete HASH160, transaction signature hash, BIP340 check, and exact debit. -/
theorem signedInput_iff (tx : Tx) (idx : UInt32) (input : Input)
    (digest stream siblings : Bytes) (payload : Option Bytes) (remaining : Nat)
    (hi : tx.inputs[idx.toNat]? = some input) (hlen : digest.length = 20)
    (hd : siblings ≠ [] ∧ siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 (encodeKeyHashSignature digest)))
    (hw : witnessSize (signedWitness digest stream siblings payload) ≤ 4000000) :
    checkInput tx idx (signedWitness digest stream siblings payload) = some (.register (.normal remaining)) ↔
      stream.length = 96 ∧
      571 + witnessSize (signedWitness digest stream siblings payload) = remaining + 91 ∧
      Hash.ripemd160 (Hash.sha256 (stream.take 32)) = digest ∧
      ∃ msg, sighash Hash.sha256 tx idx (leafHash Hash.sha256 (encodeKeyHashSignature digest))
        (payload.map (fun data => 0x50 :: data)) 0xffffffff 0 = some msg ∧
        VM.Schnorr.verify Hash.sha256 (.named 0) (stream.take 32) (stream.drop 32) msg = true := by
  rw [checkSignedInput_eq_leaf tx idx input digest stream siblings payload hi hd hc, if_pos hw]
  generalize heval : VM.evalLeaf _ _ _ _ = res
  have hf := VM.signed_iff (signedContext tx input idx (encodeKeyHashSignature digest) payload)
    digest stream hlen (571 + witnessSize (signedWitness digest stream siblings payload)) remaining
  rw [heval] at hf
  have hmsg : ∀ msg, sighash Hash.sha256 tx idx (leafHash Hash.sha256 (encodeKeyHashSignature digest))
      (payload.map (fun data => 0x50 :: data)) 0xffffffff 0 = some msg → msg.length = 32 := by
    intro msg hm
    simp [sighash, hi, guard, tagged] at hm
    rw [← hm]
    simp
  cases res <;> simp_all [signedContext] <;> grind

/-- Every way this positive-depth spend can succeed requires its matching
witness. The normal exit spends exactly 91 units, covered by the allowance. -/
theorem signedInput_accepts_iff (tx : Tx) (idx : UInt32) (input : Input)
    (digest stream siblings : Bytes) (payload : Option Bytes)
    (hi : tx.inputs[idx.toNat]? = some input) (hlen : digest.length = 20)
    (hd : siblings ≠ [] ∧ siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 (encodeKeyHashSignature digest)))
    (hw : witnessSize (signedWitness digest stream siblings payload) ≤ 4000000) :
    (checkInput tx idx (signedWitness digest stream siblings payload)).isSome ↔
      stream.length = 96 ∧ Hash.ripemd160 (Hash.sha256 (stream.take 32)) = digest ∧
      ∃ msg, sighash Hash.sha256 tx idx (leafHash Hash.sha256 (encodeKeyHashSignature digest))
        (payload.map (fun data => 0x50 :: data)) 0xffffffff 0 = some msg ∧
        VM.Schnorr.verify Hash.sha256 (.named 0) (stream.take 32) (stream.drop 32) msg = true := by
  let w := signedWitness digest stream siblings payload
  let normal := signedInput_iff tx idx input digest stream siblings payload
  have normalOnly : (checkInput tx idx w).isSome ↔
      ∃ rem, checkInput tx idx w = some (.register (.normal rem)) := by
    unfold w
    rw [checkSignedInput_eq_leaf tx idx input digest stream siblings payload hi hd hc, if_pos hw]
    have hn := VM.signed_ne_marker
      (signedContext tx input idx (encodeKeyHashSignature digest) payload)
      digest stream hlen (571 + witnessSize w)
    cases h : VM.evalLeaf (signedContext tx input idx (encodeKeyHashSignature digest) payload)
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
