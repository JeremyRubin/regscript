import RegScript.Timelocks
import RegScript.Wallet
import RegScript.Concrete
import RegScript.SLHSpec

namespace RegScript.Proof
open VM

/-- A candidate signature occurs in the supplied stream, and its message
is a signature digest of this transaction, selected leaf and annex. -/
def WitnessTxCheck (ctx : Context) (stream sig msg : Bytes) : Prop :=
  sig ≠ [] ∧ (∃ before after, stream = before ++ sig ++ after) ∧
  msg.length = 32 ∧ ∃ site flag, site ≤ 0xffffffff ∧
    flag ∈ ([0,1,2,3,0x81,0x82,0x83] : List UInt8) ∧ ctx.sighash site flag = some msg

/-- Even a verifier that allows unrelated signatures cannot open the leaf
if it refuses every transaction signature supplied in the witness. -/
def RequiresSchnorrCheck (ctx : Context) (wire : Bytes) (funds : Bytes → Nat) : Prop :=
  ∀ stream (verify : Domain → Bytes → Bytes → Bytes → Bool),
    (∀ d key sig msg, WitnessTxCheck ctx stream sig msg → verify d key sig msg = false) →
    evalLeaf {ctx with schnorr := verify} wire stream (funds stream) = none

/-- Signature rules use the concrete SLH verifier or the VM's Schnorr
verifier. A template chooses its rule when it states its wallet contract. -/
inductive SignatureRule where
  | schnorr
  | slh128s (publicKey : Vector UInt8 32)

def SignatureRule.Evidence (rule : SignatureRule) (ctx : Context) (w : Bytes) : Prop :=
  match rule with
  | .schnorr => ∃ domain key sig msg,
    WitnessTxCheck ctx w sig msg ∧ ctx.schnorr domain key sig msg = true
  | .slh128s pk => ∃ sig msg, WitnessTxCheck ctx w sig msg ∧
    SLH128s.verify pk.toArray.toList msg sig = true

/-- Native checks can be intercepted at the verifier callback. For the
in-script construction, acceptance must imply independent FIPS verification. -/
def RequiresSignature (rule : SignatureRule) (ctx : Context) (wire : Bytes)
    (funds : Bytes → Nat) : Prop :=
  match rule with
  | .schnorr => RequiresSchnorrCheck ctx wire funds
  | .slh128s _ => ∀ w, Wallet.Satisfies ctx wire funds w → rule.Evidence ctx w

/-- A RegScript leaf's semantic counterparts of the Miniscript wallet checks.
The honest wallet's available streams and the observer's capabilities after
disclosure are parameters. Witness size measures the VM stream in bytes. -/
structure StandardMiniscriptSafety (rule : SignatureRule) (ctx : Context) (wire : Bytes) (funds : Bytes → Nat)
    (policy honest : Bytes → Prop) (availableAfter : Bytes → Bytes → Prop)
    (maxWitness maxWork : Nat) : Prop where
  implements : Implements ctx wire funds policy
  signed : RequiresSignature rule ctx wire funds
  resources : ∀ w result, evalLeaf ctx wire w (funds w) = some result →
    ∃ rem, result = .normal rem ∧ w.length ≤ maxWitness ∧
      rem ≤ funds w ∧ funds w - rem ≤ maxWork
  compatibleLocks : CompatibleTimelocks wire
  nonMalleable : (∃ w, honest w ∧ policy w) → ∃ w, honest w ∧
    Wallet.NonMalleable (Wallet.Satisfies ctx wire funds) (availableAfter w) w

/-- Acceptance entails an actual witness signature on a transaction digest
under the selected rule. -/
theorem RequiresSignature.evidence {rule ctx wire funds} (signed : RequiresSignature rule ctx wire funds)
    {w} (accepted : Wallet.Satisfies ctx wire funds w) : rule.Evidence ctx w := by
  cases rule with
  | slh128s pk => exact signed w accepted
  | schnorr =>
    apply Classical.byContradiction
    intro absent
    have reject := signed w ctx.schnorr (by
      intro d key sig msg fromWitness
      cases valid : ctx.schnorr d key sig msg with
      | false => rfl
      | true => exact False.elim (absent ⟨d, key, sig, msg, fromWitness, valid⟩))
    change evalLeaf ctx wire w (funds w) = none at reject
    simp [Wallet.Satisfies, reject] at accepted

/-- Wallets can reason about their declared policy without unfolding the bytecode. -/
theorem StandardMiniscriptSafety.policy_has_signature
    {rule ctx wire funds policy honest availableAfter maxWitness maxWork}
    (safe : StandardMiniscriptSafety rule ctx wire funds policy honest availableAfter maxWitness maxWork)
    {w : Bytes} (authorized : policy w) : rule.Evidence ctx w :=
  safe.signed.evidence ((safe.implements w).mpr authorized)

/-- Pin the algorithms used by the key-hash leaf. Its caller supplies the
transaction signature digest, including the selected leaf and annex. -/
def keyHashContext (ctx : Context) : Context :=
  { ctx with
    sha256 := Hash.sha256
    ripemd160 := Hash.ripemd160
    schnorr := Schnorr.verify Hash.sha256 }

def keyHashPolicy (ctx : Context) (digest stream : Bytes) : Prop :=
  stream.length = 96 ∧ Hash.ripemd160 (Hash.sha256 (stream.take 32)) = digest ∧
  ∃ msg, ctx.sighash 0xffffffff 0 = some msg ∧ msg.length = 32 ∧
    Schnorr.verify Hash.sha256 (.named 0) (stream.take 32) (stream.drop 32) msg = true

/-- Given the matching key and a signature on this transaction, the wallet
constructs the satisfying stream by concatenating those two values. -/
theorem keyHashPolicy_of_signature (ctx : Context) (digest key sig msg : Bytes)
    (keySize : key.length = 32) (sigSize : sig.length = 64)
    (hash : Hash.ripemd160 (Hash.sha256 key) = digest)
    (sighash : ctx.sighash 0xffffffff 0 = some msg) (msgSize : msg.length = 32)
    (valid : Schnorr.verify Hash.sha256 (.named 0) key sig msg = true) :
    keyHashPolicy ctx digest (key ++ sig) := by
  unfold keyHashPolicy
  have htake : (key ++ sig).take 32 = key := by rw [← keySize, List.take_left]
  have hdrop : (key ++ sig).drop 32 = sig := by rw [← keySize, List.drop_left]
  exact ⟨by simp [keySize, sigSize], by simpa [htake] using hash,
    msg, sighash, msgSize, by simpa [htake, hdrop] using valid⟩

/-- Availability after publication of an honest witness. Binding refers to
the keys and signatures this observer can supply for this spend. -/
structure KeyHashAvailability (ctx : Context) (digest : Bytes)
    (honest : Bytes → Prop) (availableAfter : Bytes → Bytes → Prop) : Prop where
  disclosed : ∀ w, honest w → keyHashPolicy ctx digest w → availableAfter w w
  keyBinding : ∀ w, honest w → keyHashPolicy ctx digest w → ∀ other, availableAfter w other →
    Hash.ripemd160 (Hash.sha256 (other.take 32)) = digest → w.take 32 = other.take 32
  signatureBinding : ∀ w, honest w → keyHashPolicy ctx digest w → ∀ other msg,
    availableAfter w other → ctx.sighash 0xffffffff 0 = some msg →
    Schnorr.verify Hash.sha256 (.named 0) (w.take 32) (other.drop 32) msg = true →
    w.drop 32 = other.drop 32

private theorem keyHash_normal (ctx : Context) (digest stream : Bytes)
    (hd : digest.length = 20) (budget rem : Nat) :
    evalLeaf (keyHashContext ctx) (encodeKeyHashSignature digest) stream budget =
      some (.normal rem) ↔ keyHashPolicy ctx digest stream ∧ budget = rem + 241 := by
  rw [signed_iff _ _ _ hd]
  simp [keyHashContext, keyHashPolicy, and_assoc, and_left_comm, and_comm]

theorem keyHash_implements (ctx : Context) (digest : Bytes) (hd : digest.length = 20)
    (funds : Bytes → Nat) (funded : ∀ w, 241 ≤ funds w) :
    Implements (keyHashContext ctx) (encodeKeyHashSignature digest) funds
      (keyHashPolicy ctx digest) := by
  intro w
  constructor
  · intro sat
    cases he : evalLeaf (keyHashContext ctx) (encodeKeyHashSignature digest) w (funds w) with
    | none => simp [he] at sat
    | some r =>
      cases r with
      | marker => exact False.elim (signed_ne_marker _ _ _ hd _ he)
      | normal rem => exact ((keyHash_normal ctx digest w hd _ rem).mp he).1
  · intro policy
    have enough := funded w
    have run := (keyHash_normal ctx digest w hd (funds w) (funds w - 241)).mpr
      ⟨policy, by omega⟩
    simp [run]

private theorem keyHash_signed (ctx : Context) (digest : Bytes) (hd : digest.length = 20)
    (funds : Bytes → Nat) :
    RequiresSignature .schnorr (keyHashContext ctx) (encodeKeyHashSignature digest) funds := by
  intro w verify refuses
  let altered := {keyHashContext ctx with schnorr := verify}
  change evalLeaf altered _ _ _ = none
  cases run : evalLeaf altered (encodeKeyHashSignature digest) w (funds w) with
  | none => rfl
  | some r =>
    exfalso
    cases r with
    | marker => exact signed_ne_marker _ _ _ hd _ run
    | normal rem =>
      obtain ⟨size, _, _, _, msg, hm, hmSize, hsig⟩ := (signed_iff _ _ _ hd _ rem).mp run
      have sigSize : (w.drop 32).length = 64 := by simp [size]
      have present : WitnessTxCheck (keyHashContext ctx) w (w.drop 32) msg := by
        refine ⟨?_, ⟨w.take 32, [], by simp⟩, hmSize, 0xffffffff, 0, by decide, by decide, hm⟩
        intro empty
        simp [empty] at sigSize
      have denied := refuses (.named 0) (w.take 32) (w.drop 32) msg present
      change verify _ _ _ _ = true at hsig
      simp [denied] at hsig

/-- The signed key-hash leaf meets the RegScript safety profile for every
20-byte commitment. Only the non-malleability field uses availability. -/
theorem keyHash_standardMiniscriptSafety (ctx : Context) (digest : Vector UInt8 20)
    (funds : Bytes → Nat) (honest : Bytes → Prop) (availableAfter : Bytes → Bytes → Prop)
    (funded : ∀ w, 241 ≤ funds w)
    (access : KeyHashAvailability ctx digest.toArray.toList honest availableAfter) :
    StandardMiniscriptSafety .schnorr (keyHashContext ctx) (encodeKeyHashSignature digest.toArray.toList)
      funds (keyHashPolicy ctx digest.toArray.toList) honest availableAfter 96 241 := by
  let d := digest.toArray.toList
  have hd : d.length = 20 := by simp [d]
  have exactPolicy := keyHash_implements ctx d hd funds funded
  refine ⟨exactPolicy, keyHash_signed ctx d hd funds, ?_, signed_compatibleTimelocks d hd, ?_⟩
  · intro w result run
    cases result with
    | marker => exact False.elim (signed_ne_marker _ _ _ hd _ run)
    | normal rem =>
      obtain ⟨⟨size, _⟩, cost⟩ := (keyHash_normal ctx d w hd _ rem).mp run
      exact ⟨rem, rfl, by omega, by omega, by omega⟩
  · rintro ⟨w, hw, hp⟩
    exact ⟨w, hw, Wallet.signed_nonMalleable (keyHashContext ctx) d w hd funds
      (availableAfter w) ((exactPolicy w).mpr hp) (access.disclosed w hw hp)
      (access.keyBinding w hw hp) (access.signatureBinding w hw hp)⟩

end RegScript.Proof
