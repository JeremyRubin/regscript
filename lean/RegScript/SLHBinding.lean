import RegScript.SLHMessage
import RegScript.SLHForsBinding
import RegScript.SLHHypertreeBinding

namespace RegScript.SLH128s

/-- The effective H_msg output for SHA2-128s occupies 231 bits of the
30-byte digest: fourteen 12-bit indices, a 54-bit tree and a 9-bit leaf. -/
def SameSelection (left right : Bytes) : Prop :=
  (∀ i < 14, bits left (12*i) 12 = bits right (12*i) 12) ∧
  bits left 170 54 = bits right 170 54 ∧ bits left 231 9 = bits right 231 9

/-- A collision in FORS or the hypertree, or a nonempty WOTS chain
return to its signature block, on the two identified verification runs. -/
def VerificationMerge (pad sig left right : Bytes) : Prop :=
  let a := bits left 170 54
  let b := bits right 170 54
  let i := bits left 231 9
  let j := bits right 231 9
  HypertreeMerge pad sig 0 7 (forsRoot pad left sig a i) (forsRoot pad right sig b j) a b i j ∨
    (a = b ∧ i = j ∧ ForsMerge pad left right sig a i)

private theorem root_selection (pad sig left right : Bytes) (hs : sig.length = 7856)
    (eq :
      hypertreeRoot pad (forsRoot pad left sig (bits left 170 54) (bits left 231 9))
        sig (bits left 170 54) (bits left 231 9) =
      hypertreeRoot pad (forsRoot pad right sig (bits right 170 54) (bits right 231 9))
        sig (bits right 170 54) (bits right 231 9)) :
    SameSelection left right ∨ VerificationMerge pad sig left right := by
  let a := bits left 170 54
  let b := bits right 170 54
  let i := bits left 231 9
  let j := bits right 231 9
  have tFit (d : Bytes) : bits d 170 54 < 256^8 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^54)) (by decide)
  have lFit (d : Bytes) : bits d 231 9 < 256^4 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^9)) (by decide)
  have ht := hypertree_eq_or_merge pad sig 0 7
    (forsRoot pad left sig a i) (forsRoot pad right sig b j) a b i j
    (tFit _) (tFit _) (lFit _) (lFit _) (hash16_length _) (hash16_length _) hs (by decide) eq
  rcases ht with ⟨roots, addr⟩ | htMerge
  · obtain ⟨trees, leaves⟩ := addr (by decide)
    rw [←trees, ←leaves] at roots
    rcases fors_indices_eq_or_merge pad left right sig a i hs roots with digits | fMerge
    · exact .inl ⟨digits, trees, leaves⟩
    · exact .inr (.inr ⟨trees, leaves, fMerge⟩)
  · exact .inr (.inl htMerge)

/-- Each alternative concerns bytes in these two specific replays. The
middle case accounts for the nine H_msg bits the parameter set discards. -/
def DigestBindingEvent (pad header sig a b : Bytes) : Prop :=
  let randomizer := element sig 0
  let left := messageDigest (pad.take 16) header randomizer a
  let right := messageDigest (pad.take 16) header randomizer b
  MessageHashCollision (pad.take 16) header randomizer a b ∨
    (left ≠ right ∧ SameSelection left right) ∨ VerificationMerge pad sig left right

theorem computedRoot_message_binding (pad header sig a b : Bytes) (hs : sig.length = 7856)
    (roots : computedRoot pad header a sig = computedRoot pad header b sig) :
    a = b ∨ DigestBindingEvent pad header sig a b := by
  let seed := pad.take 16
  let r := element sig 0
  let left := messageDigest seed header r a
  let right := messageDigest seed header r b
  by_cases same : left = right
  · rcases messageDigest_binding seed header r a b same with eq | collision
    · exact .inl eq
    · exact .inr (.inl collision)
  · rcases root_selection pad sig left right hs roots with alias | collision
    · exact .inr (.inr (.inl ⟨same, alias⟩))
    · exact .inr (.inr (.inr collision))

/-- For every public key and signature verifying on two transaction
digests, either the digests agree or the two concrete verification traces
exhibit a digest alias, truncated-hash collision, or WOTS chain return. -/
theorem verify_digest_binding (pk sig a b : Bytes)
    (first : verify pk a sig = true) (second : verify pk b sig = true) :
    a = b ∨ DigestBindingEvent (seedPad pk) (pureHeader bitcoinContext pk) sig a b := by
  obtain ⟨_, _, hs, rootA⟩ := (verify_iff ..).mp first
  obtain ⟨_, _, _, rootB⟩ := (verify_iff ..).mp second
  exact computedRoot_message_binding _ _ _ _ _ hs (rootA.trans rootB.symm)

end RegScript.SLH128s
