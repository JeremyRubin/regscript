import RegScript.Signed

namespace RegScript.Wallet
open VM

/-- The physical witness size, hence its initial budget, may vary with the stream. -/
def Satisfies (ctx : Context) (wire : Bytes) (budget : Bytes → Nat) (stream : Bytes) : Prop :=
  (evalLeaf ctx wire stream (budget stream)).isSome

/-- An observer can supply the original satisfaction but cannot supply a
distinct satisfying stream. Availability is an explicit assumption of the
protocol using the script. The statement concerns a fixed leaf and transaction. -/
def NonMalleable (accept available : Bytes → Prop) (original : Bytes) : Prop :=
  accept original ∧ available original ∧
    ∀ other, available other → accept other → original = other

private theorem signed_normal (ctx : Context) (digest stream : Bytes) (hd : digest.length = 20)
    (budget : Bytes → Nat) (h : Satisfies ctx (encodeKeyHashSignature digest) budget stream) :
    ∃ rem, evalLeaf ctx (encodeKeyHashSignature digest) stream (budget stream) = some (.normal rem) := by
  unfold Satisfies at h
  cases hr : evalLeaf ctx (encodeKeyHashSignature digest) stream (budget stream) with
  | none => simp [hr] at h
  | some r =>
    cases r with
    | normal rem => exact ⟨rem, rfl⟩
    | marker => exact False.elim (signed_ne_marker ctx digest stream hd _ hr)

/-- Any second satisfaction must present a second key with the same HASH160,
or another valid signature for the original key on exactly the same message. -/
theorem alternative_signed (ctx : Context) (digest a b : Bytes) (hd : digest.length = 20)
    (budget : Bytes → Nat) (ha : Satisfies ctx (encodeKeyHashSignature digest) budget a)
    (hb : Satisfies ctx (encodeKeyHashSignature digest) budget b) (hne : a ≠ b) :
    ((a.take 32 ≠ b.take 32) ∧ ctx.ripemd160 (ctx.sha256 (a.take 32)) = digest ∧
      ctx.ripemd160 (ctx.sha256 (b.take 32)) = digest) ∨
    (a.take 32 = b.take 32 ∧ a.drop 32 ≠ b.drop 32 ∧
      ∃ msg, ctx.sighash 0xffffffff 0 = some msg ∧
        ctx.schnorr (.named 0) (a.take 32) (a.drop 32) msg = true ∧
        ctx.schnorr (.named 0) (a.take 32) (b.drop 32) msg = true) := by
  obtain ⟨ra, ea⟩ := signed_normal ctx digest a hd budget ha
  obtain ⟨rb, eb⟩ := signed_normal ctx digest b hd budget hb
  obtain ⟨_, _, _, hka, m, hm, _, sa⟩ := (signed_iff ctx digest a hd _ ra).mp ea
  obtain ⟨_, _, _, hkb, n, hn, _, sb⟩ := (signed_iff ctx digest b hd _ rb).mp eb
  by_cases hk : a.take 32 = b.take 32
  · right
    have hs : a.drop 32 ≠ b.drop 32 := by
      intro h
      apply hne
      calc a = a.take 32 ++ a.drop 32 := (List.take_append_drop ..).symm
           _ = b.take 32 ++ b.drop 32 := by rw [hk, h]
           _ = b := List.take_append_drop ..
    have hmn := Option.some.inj (hm.symm.trans hn)
    exact ⟨hk, hs, m, hm, sa, by simpa [hk, hmn] using sb⟩
  · exact Or.inl ⟨hk, hka, hkb⟩

/-- A wallet can discharge the two availability hypotheses using its threat
model. This theorem makes no assumption of global hash injectivity or unique signatures. -/
theorem signed_nonMalleable (ctx : Context) (digest original : Bytes)
    (hd : digest.length = 20) (budget : Bytes → Nat) (available : Bytes → Prop)
    (sat : Satisfies ctx (encodeKeyHashSignature digest) budget original)
    (known : available original)
    (keyBinding : ∀ w, available w → ctx.ripemd160 (ctx.sha256 (w.take 32)) = digest →
      original.take 32 = w.take 32)
    (signatureBinding : ∀ w msg, available w → ctx.sighash 0xffffffff 0 = some msg →
      ctx.schnorr (.named 0) (original.take 32) (w.drop 32) msg = true →
      original.drop 32 = w.drop 32) :
    NonMalleable (Satisfies ctx (encodeKeyHashSignature digest) budget) available original := by
  refine ⟨sat, known, ?_⟩
  intro other access accepted
  apply Classical.byContradiction
  intro h
  rcases alternative_signed ctx digest original other hd budget sat accepted h with
    ⟨hk, _, hhash⟩ | ⟨_, hs, msg, hm, _, hsig⟩
  · exact hk (keyBinding other access hhash)
  · exact hs (signatureBinding other msg access hm hsig)

end RegScript.Wallet
