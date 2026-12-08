import RegScript.SLHOpening
import RegScript.SLHVerified
import RegScript.MiniscriptSafety

namespace RegScript.SLH
open VM SLH128s Proof

private theorem opening_fields (pk w : Bytes) (hp : pk.length = 32) (hw : w.length = 7984)
    (opened : w.take 128 = opening pk) :
    w.take 64 = seedPad pk ∧ (w.drop 64).take 64 = pureHeader bitcoinContext pk := by
  rw [show 128 = 64+64 by decide, List.take_add] at opened
  have width : (w.take 64).length = (seedPad pk).length := by simp [hw, seedPad, hp]
  have head := congrArg (List.take (w.take 64).length) opened
  have tail := congrArg (List.drop (w.take 64).length) opened
  unfold opening at head tail
  rw [List.take_left, width, List.take_left] at head
  rw [List.drop_left, width, List.drop_left] at tail
  exact ⟨head,tail⟩

private theorem public_root (pk : Bytes) (hp : pk.length = 32) :
    ((pureHeader bitcoinContext pk).drop 16).take 16 = pk.drop 16 := by
  simp [pureHeader, List.drop_append, hp]

theorem accepted_verifies (ctx : Context) (pk w : Bytes)
    (hp : pk.length = 32) (funds : Nat)
    (accepted : (evalLeaf {ctx with sha256 := Hash.sha256} (program (commitment pk)) w funds).isSome) :
    OpeningCollision pk w ∨ ∃ msg, ctx.sighash 0xffffffff 0 = some msg ∧
      verify pk msg (w.drop 128) = true := by
  have hk : (commitment pk).length = 32 := by simp [commitment]
  have hw := accepted_stream_length _ _ _ hk _ accepted
  rcases accepted_canonical_opening ctx pk w funds accepted with opened | coll
  · obtain ⟨msg, lookup, size, root⟩ := accepted_computedRoot ctx _ _ hk _ accepted
    obtain ⟨pad, header⟩ := opening_fields pk w hp hw opened
    rw [pad, header, public_root pk hp] at root
    exact .inr ⟨msg, lookup, (verify_iff ..).mpr ⟨size, hp, by simp [hw], root⟩⟩
  · exact .inl coll

/-- Excluding a second 128-byte opening of this key commitment supplies
the wallet signature rule. The preceding theorem exposes either witness. -/
theorem requiresSignature (ctx : Context) (pk : Vector UInt8 32)
    (funds : Bytes → Nat)
    (keyBinding : ∀ candidate : Bytes, candidate.length = 128 →
      Hash.sha256 candidate = commitment pk.toArray.toList → candidate = opening pk.toArray.toList) :
    RequiresSignature (.slh128s pk) {ctx with sha256 := Hash.sha256}
      (program (commitment pk.toArray.toList)) funds := by
  intro w accepted
  let key := pk.toArray.toList
  have hp : key.length = 32 := by simp [key]
  have hk : (commitment key).length = 32 := by simp [commitment]
  have hw := accepted_stream_length _ _ _ hk _ accepted
  rcases accepted_verifies ctx key w hp (funds w) accepted with coll | ⟨msg, lookup, valid⟩
  · exact False.elim (coll.1 (keyBinding (w.take 128) (by simp [hw]) coll.2))
  · have hsig : w.drop 128 ≠ [] := by
      intro empty
      have len := congrArg List.length empty
      simp [hw] at len
    exact ⟨w.drop 128, msg, ⟨hsig, ⟨w.take 128, [], by simp⟩,
      ((verify_iff ..).mp valid).1, 0xffffffff, 0, by decide, by decide, lookup⟩, valid⟩

end RegScript.SLH
