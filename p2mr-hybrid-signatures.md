```
  BIP: ?
  Layer: Applications
  Title: Two-Branch P2MR Hash-Based Signatures
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

A wallet can make its first spend with a **573-byte** witness and keep
a way to replace it after the one-time key is used. The output commits
to two RegScript leaves. One checks a fresh Winternitz key. The other
checks a reusable Pure SLH-DSA-SHA2-128s key and takes an **8,052-byte**
witness. Each witness includes the chosen program and the other
program’s leaf hash.
[Register Script](register-script.md) · [One-time verifier](one-time-wots.md) ·
[SLH-DSA verifier](slh-dsa-sha2-128s-script.md)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

Signing uses up a Winternitz key before anything appears on chain. A
wallet that has to raise the fee or restore a backup with incomplete
signing records needs another way to authorize the still-unspent
output. The reusable key also covers a second payment to the same
address, even after the one-time key has been retired.

## Specification

### Output construction

Obtain independent signing material for the two branches. Generate a
fresh one-time key for each newly issued address. Let `W` be the
86-byte compact Winternitz program for its public commitment (profile
`0x0d`, 26 radix-32 chains and digit sum 543), and `F` the 157-byte
program for the FIPS 205 public key and context specified
in the companion BIP. A wallet may reuse the stateless key within the
signature scheme's usage bounds. [One-time key and program](one-time-wots.md) ·
[Exact FIPS program](slh-dsa-sha2-128s-script.md#script)

Use the register leaf version `v` for both leaves. The vectors use the
provisional value `0xda`. In the following formulas, `||` means
concatenation, `CS` is Bitcoin CompactSize, and `lo` and `hi` sort
the two 32-byte strings in unsigned lexicographic order.

```text
leaf(P)      = TaggedHash("TapLeaf", v || CS(len(P)) || P)
w            = leaf(W)
f            = leaf(F)
root         = TaggedHash("TapBranch", lo(w,f) || hi(w,f))
scriptPubKey = 0x52 || 0x20 || root
```

The output has exactly these two leaves. Back up enough public information
to reconstruct the receiving policy and its proofs. For example, a
descriptor may store both scripts, or the FIPS public key, the one-time
public commitment and their template versions. A fallback-only recovery
record can instead retain `w` with the FIPS key and template. The output
root alone does not supply the sibling hash needed to spend it.
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki)

### Input witness

| Path | Witness items in serialization order |
| --- | --- |
| One-time | One-time stream item, `W`, `(v OR 1) \|\| f`, optional annex |
| Stateless | 7,856-byte FIPS signature, `F`, `(v OR 1) \|\| w`, optional annex |

The control block is 33 bytes in either case. Apply P2MR authentication
and the selected leaf's signature, execution and resource rules. Use
`SIGHASH_DEFAULT` and the companion draft's transaction digest for that
input and exact leaf. The annex, when present, is fixed before signing.
The selected TapLeaf hash enters the signature message, and the default
sighash commits to the spent scriptPubKeys. The two branches therefore
sign different messages even on the same unsigned transaction. No
branch-selector byte or additional signature format is needed.
[BIP 341 signature message](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki#common-signature-message) ·
[BIP 342 extension](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#signature-validation)

### One-time signing state

A signer MUST sign at most one distinct message with a given one-time
key, including across different outputs and copies of the wallet. Before
signing, record the key as used in a durable, atomic operation shared by
all signers. If the signer cannot confirm the key is fresh, it MUST use
the stateless path. A signing attempt can use up the key even if it ends
without a signature.

A wallet can resend an identical saved transaction. Once the one-time
key has signed, use the reusable path for any replacement that changes
the digest, for a new annex, for a second output at the same address, or
for a new transaction after a reorganization. Keep the key retired even
if the original transaction was rejected, stayed unconfirmed, or was
removed from the chain.

After a backup restore, a wallet with incomplete signing records can
reconstruct the old output policies and spend with their reusable keys.
It must also keep retired one-time keys out of newly generated addresses.
[One-time signing rules](one-time-wots.md#key-retirement)

## Rationale

SHRINCS combines a tree of one-time keys with a stateless signer in
one signature scheme. Here the P2MR control block identifies the selected
verifier and authenticates its sibling. The witness carries just one
program and its input stream, with no extra branch selector. Each
one-time key gives one compact signing opportunity. A wallet can use
a standard FIPS 205 signer for the other branch. Additional one-time
branches require a different tree. Each extra level traversed adds
32 control-block bytes and may also increase the length prefix of
the control block.
[SHRINCS specification](https://github.com/bitcoin/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md)

## Security Considerations

Either key alone authorizes a spend. Security therefore depends on both
branches, their independent key material, the one-time discipline,
the transaction digest and the P2MR commitments. The standard FIPS 205
branch cannot revoke a compromised one-time key. Both signers must
authenticate the full receiving policy when constructing an output.
If several outputs reuse the same FIPS key and program, their one-time
spends reveal the same sibling hash and can be linked on chain.

Under binding hash commitments, an unauthorized fresh-message spend
through this tree gives a forgery against its selected branch. A bound
for the combined policy must account for forgeries against either
signature scheme as well as failures of the commitments. FIPS 205
specifies the stateless signature. A concrete multi-key quantum
security bound for the compact one-time profile remains open.
Wallet signing-state rules apply even when a signed input never appears
on chain.

## Backward Compatibility

This template requires the proposed P2MR output and register leaf to
activate before funds rely on either signature. It introduces no
additional opcode, leaf version or sighash mode.

## Verification

The tests check that each control block and signature binds to its
own leaf. The signed-spend replay compares both branches across
implementations. Agreement on these examples cannot establish that a
wallet retires each one-time key or prove the signature schemes secure.
[Interpreter and receipt checks](lean/README.md#replay-current-spend-fixtures) ·
[Stateless verifier checks](slh-dsa-sha2-128s-script.md#verification) ·
[Branch tests](demo/test_p2mr_hybrid_signatures.py)

## Reference Implementation and Test Vectors

The [reference demo](demo/p2mr_hybrid_signatures.py) and
[tests](demo/test_p2mr_hybrid_signatures.py) construct both scripts and
verify alternative witnesses for the same transaction spending the same
output. Its scriptPubKey is
`52204b5a2579c42c82881d63db92626861c41118854fd7175a73bbb4b2b667b2269e`.
The control block for either leaf discloses its sibling's hash, so the
33-byte proof already included in each measurement covers both choices.
[Signed spend vectors](demo/vectors/p2mr_hybrid_deque_spend.json)

| Path | Script bytes | Signature bytes | Witness bytes, no annex | Executed ticks | Available ticks |
| --- | ---: | ---: | ---: | ---: | ---: |
| Compact one-time Winternitz | 86 | 432 | 573 | 645 | 2,948 |
| Pure SLH-DSA-SHA2-128s | 157 | 7,856 | 8,052 | 7,691 | 32,864 |

The 8,052-byte FIPS witness supplies 32,864 ticks without an annex,
covering the 12,278-tick upper bound. The recorded FIPS signature takes
1,830 rounds across 229 nonempty chains. Every valid one-time signature
takes `26 × 31 − 543 = 263` verification rounds.
[One-time verifier](one-time-wots.md) · [Hybrid spend tests](demo/test_p2mr_hybrid_signatures.py)
