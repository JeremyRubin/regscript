import RegScript.Timelocks
import RegScript.Wallet
import RegScript.Concrete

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
def RequiresSignature (ctx : Context) (wire : Bytes) (funds : Bytes → Nat) : Prop :=
  ∀ stream (verify : Domain → Bytes → Bytes → Bytes → Bool),
    (∀ d key sig msg, WitnessTxCheck ctx stream sig msg → verify d key sig msg = false) →
    evalLeaf {ctx with schnorr := verify} wire stream (funds stream) = none

/-- A RegScript leaf's semantic counterparts of the Miniscript wallet checks.
The honest wallet's available streams and the observer's capabilities after
disclosure are parameters. Witness size measures the VM stream in bytes. -/
structure StandardMiniscriptSafety (ctx : Context) (wire : Bytes) (funds : Bytes → Nat)
    (policy honest : Bytes → Prop) (availableAfter : Bytes → Bytes → Prop)
    (maxWitness maxWork : Nat) : Prop where
  implements : Implements ctx wire funds policy
  signed : RequiresSignature ctx wire funds
  resources : ∀ w result, evalLeaf ctx wire w (funds w) = some result →
    ∃ rem, result = .normal rem ∧ w.length ≤ maxWitness ∧
      rem ≤ funds w ∧ funds w - rem ≤ maxWork
  compatibleLocks : CompatibleTimelocks wire
  nonMalleable : (∃ w, honest w ∧ policy w) → ∃ w, honest w ∧
    Wallet.NonMalleable (Wallet.Satisfies ctx wire funds) (availableAfter w) w

end RegScript.Proof
