import RegScript.SLHDigest

namespace RegScript.SLH
open VM SLH128s

/-- A distinct 128-byte opening with exactly the SHA-256 hash of the
canonical public-key opening. Both candidate preimages are explicit. -/
def OpeningCollision (pk w : Bytes) : Prop :=
  w.take 128 ≠ opening pk ∧ Hash.sha256 (w.take 128) = Hash.sha256 (opening pk)

theorem accepted_opening_hash (ctx : Context) (k w : Bytes) (hk : k.length = 32) (funds : Nat)
    (accepted : (evalLeaf {ctx with sha256 := Hash.sha256} (program k) w funds).isSome) :
    Hash.sha256 (w.take 128) = k := by
  rw [show 128 = 64+64 by decide, List.take_add]
  exact accepted_opening ctx k w hk funds accepted

theorem accepted_canonical_opening (ctx : Context) (pk w : Bytes) (funds : Nat)
    (accepted : (evalLeaf {ctx with sha256 := Hash.sha256} (program (commitment pk)) w funds).isSome) :
    w.take 128 = opening pk ∨ OpeningCollision pk w := by
  by_cases same : w.take 128 = opening pk
  · exact .inl same
  · exact .inr ⟨same, accepted_opening_hash _ _ _ (by simp) _ accepted⟩

/-- In a run of the actual program committed for pk, the H_msg register
uses that key's padded seed, the canonical Pure context, the signature's
randomizer and the default transaction digest, or a specific opening of
the program commitment collides with the canonical one. -/
theorem accepted_key_messageDigest (ctx : Context) (pk w : Bytes)
    (hpk : pk.length = 32) (funds : Nat)
    (accepted : (evalLeaf {ctx with sha256 := Hash.sha256} (program (commitment pk)) w funds).isSome) :
    OpeningCollision pk w ∨ ∃ msg mid, ctx.sighash 0xffffffff 0 = some msg ∧ msg.length = 32 ∧
      execCode {ctx with sha256 := Hash.sha256} (.start (program (commitment pk)) (code (commitment pk)))
        (digestCode (commitment pk)) {stream := w, work := funds} = some mid ∧ mid.registers 7 = msg ∧
      mid.registers 8 = messageDigest ((seedPad pk).take 16) (pureHeader bitcoinContext pk)
        (element (w.drop 128) 0) msg := by
  rcases accepted_canonical_opening ctx pk w funds accepted with same | collision
  · have hk : (commitment pk).length = 32 := by simp [commitment]
    have hw := accepted_stream_length _ _ _ hk _ accepted
    rw [show 128 = 64+64 by decide, List.take_add] at same
    have width : (w.take 64).length = (seedPad pk).length := by simp [hw, seedPad, hpk]
    have head := congrArg (List.take (w.take 64).length) same
    have tail := congrArg (List.drop (w.take 64).length) same
    unfold opening at head tail
    rw [List.take_left, width, List.take_left] at head
    rw [List.drop_left, width, List.drop_left] at tail
    have seed := congrArg (List.take 16) head
    rw [List.take_take] at seed
    change w.take 16 = (seedPad pk).take 16 at seed
    obtain ⟨msg, mid, lookup, size, run, r7, _, r8⟩ :=
      accepted_messageDigest ctx _ w hk funds accepted
    exact .inr ⟨msg, mid, lookup, size, run, r7, by simpa only [seed, tail, element, Nat.zero_mul, Nat.mul_zero, List.drop_zero] using r8⟩
  · exact .inl collision

end RegScript.SLH
