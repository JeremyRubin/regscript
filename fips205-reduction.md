# FIPS 205 reduction target for P2MR authorization

This note states a conditional reduction for a P2MR Script path that
verifies **exact** SLH-DSA-SHA2-128s signatures. The relevant standard is
[FIPS 205][fips205], especially Algorithms 20 and 24 and Section 11.

## Exact verification target

Fix the context byte string
`C = b"Bitcoin/P2MR/SLH-DSA-SHA2-128s"` (30 bytes). Fix
`SIGHASH_DEFAULT` and the executable compact scalar leaf. For
transaction `T` with its spent outputs, input
index `i`, exact encoded Script item `e`, and optional annex `a`, let
`d(T,i,e,a)` be the 32-byte BIP 341/342-style
`TapSighash` with `ext_flag=1`, the TapLeaf hash of `e`, and
`codesep_pos=0xffffffff`. The digest includes the BIP 341 annex
commitment when an annex is present. The scalar program's `SIGHASH`
instruction obtains this digest for the current input. BIP 341 defines
the covered fields, and BIP 342 defines the Script-path extension.
[Application BIP](slh-dsa-sha2-128s-script.md) · [BIP 341][bip341] · [BIP 342][bip342]

The authorization key must be the full 32-byte FIPS public key
`PK = PK.seed || PK.root`, bound by the funded P2MR commitment. A valid
signature is a FIPS 205 SHA2-128s signature on the **32-byte content**
`d(T,i,e,a)` through the *pure* external interface.

```text
M' = 0x00 || 0x1e || C || d(T,i,e,a)
signature_valid = slh_verify_internal_SHA2_128s(M', SIG, PK)
```

An external Pure signer calls `slh_sign(d(T,i,e,a), C, SK)` and produces
the standard 7,856-byte signature. The compact Script contains the
SHA256 digest of `PK.seed || zero48 || PK || 0x00 || 0x1e || C`. Its
four fixed reads of 64, 16, 16 and 32 bytes and that commitment bind the key and context
before either enters the FIPS computation. [Pure interface, Algorithms
22 and 24][fips205-pure] · [Compact template](slh-dsa-sha2-128s-script.md)

Every accepting spend through this template yields a standard-valid
signature on the same digest. Conversely, a standard-valid signature
supplies an accepting witness when the metadata and signature occupy the single
stream item in the specified order, the leaf and control path authenticate, and the witness
funds execution. The 8,220-byte depth-one witness supplies 33,536 units,
covering the verifier's upper bound of 7,684 for every valid signature.
An optional annex must be fixed before signing because it changes the digest. [Application BIP](slh-dsa-sha2-128s-script.md)

## Conditional reduction game

Consider a fixed P2MR output whose intended authorization path commits
to `PK` and accepts through an exact verifier as above. The game assumes:

1. `PK` came from honest FIPS 205 SHA2-128s key generation; the signer
   uses the same fixed context `C` and signs at most the standard's
   `2^64`-message claim limit.
2. The funded output binds the exact encoded leaf and `PK`; no alternative
   leaf, unknown-version success path, or delegation path counts as a win
   through this authorization condition.
3. The verifier, signature parsing, chunk ordering, digest calculation,
   and failure behavior are bit exact. `SIGHASH_DEFAULT` cannot be
   substituted with a weaker hash type, and no witness item supplies an
   arbitrary message in place of `d(T,i,e,a)`.

Give an adversary `PK` and a signing oracle for adaptively selected
32-byte digests under context `C`. The adversary wins the **new-digest
spend game** if it produces an accepted spend through this leaf with
digest `d*` that was never submitted to that signing oracle. A reduction
extracts `SIG*` from the witness and outputs `(d*, SIG*)` as a valid
FIPS 205 existential forgery. The reduction needs only the implication
from spend acceptance to standard verification on the same message
and key.

For a wallet that authorizes specific transactions, two distinct covered
encodings that yield the same signed digest constitute a binding failure
in TapSighash or its subhashes. Substitution of the committed leaf, key
or context also requires a binding failure in the Merkle commitment or
the in-Script metadata digest. For the fixed-path game and faithful
implementation, these terms give the following bound.

```text
Adv(unauthorized covered spend)
  <= Adv(FIPS205-SHA2-128s EUF-CMA)
   + Adv(BIP341/342 digest binding)
   + Adv(P2MR leaf binding)
   + Adv(SHA256 key/context commitment binding).
```

This is a **conditional composition argument**, not a proof of the
underlying FIPS security claim, SHA256 collision resistance, P2MR
binding, or correctness of an implementation.
[FIPS 205 Section 11][fips205-params] describes its category-1 EUF-CMA
claim for at most `2^64` signatures per key. Its Section 10.2 notes that an application
digest signed by the pure interface needs at least `2n` bytes to retain
`8n` bits of classical collision strength; 32-byte `d` meets this
**length** condition for `n=16`. That does not by itself establish the
security or FIPS approval status of Bitcoin's tagged, composite
TapSighash construction. [FIPS 205 Section 10.2][fips205-prehash]
also warns that collisions in an application digest can forge messages.

## Scope of the claim

`SIGHASH_DEFAULT` commits to the BIP 341-defined transaction fields,
including all input outpoints, amounts, spent scriptPubKeys, sequences,
all outputs, the current input index, and any annex; the Script-path
extension commits to the leaf and code-separator position. It does not
commit to every witness item of every input. Different witness data
with the same covered fields is not a TapSighash collision. Inputs that
delegate to a signed input also need their own input-specific conditions
validated; this reduction only addresses the signature authorization
predicate. [BIP 341][bip341] and the
[delegation draft](scoped-authorization-delegation.md) define those
separate scopes.

Ordinary EUF-CMA does not prove that a message has one valid signature,
that WTXIDs are unique, or that a key owner cannot arrange two messages
with one signature. FIPS 205 explicitly distinguishes its EUF-CMA claim
from the stronger *message-bound signatures* property and discusses
`H_msg` collisions for that property. Its signing randomness and honest
key generation are off-chain assumptions; consensus verification cannot
certify a FIPS-validated signing module.
[FIPS 205 Section 11][fips205-params] and [Section 3.1][fips205-keygen]
give those limits.

## Compact Script instantiation

The 197-byte scalar template reads the two committed metadata fields
followed by the standard signature in FIPS order. It computes `H_msg`,
the FORS indices, the WOTS+ digits and checksums, and the XMSS addresses
from authenticated inputs. For each hypertree layer a bounded loop uses
`SLICE` to select each digit and `CHAIN` to advance the corresponding
signature element. The ordered endpoints determine the WOTS+ public key.
`PATH` folds its authentication path to obtain the XMSS root. The final
equality check binds the seventh root to the committed `PK.root`.
[Application BIP](slh-dsa-sha2-128s-script.md) · [Compiler](demo/register_fips205.py)

The independent trace reproduces NIST ACVP verification cases. The
signed-spend tests exercise the register interpreter and reject a
corrupted WOTS+ signature element. Other leaf encodings have their
own leaf hashes and signing digests.
Deployment still requires a consensus implementation, adversarial
block benchmarks, cross-implementation vectors and activation rules.
[Independent trace](demo/fips205_reference.py) ·
[ACVP tests](demo/test_fips205_acvp.py) · [Script tests](demo/test_register_stack.py) ·
[Design comparisons](studies/opcode-design-space.md)

[fips205]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf
[fips205-params]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53
[fips205-pure]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=51
[fips205-prehash]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=48
[fips205-keygen]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf
[bip341]: ../bip-0341.mediawiki
[bip342]: ../bip-0342.mediawiki
