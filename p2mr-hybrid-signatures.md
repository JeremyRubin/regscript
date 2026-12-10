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

This document specifies a depth-one P2MR output with two independently
sufficient spending paths. The compact path uses a fresh one-time
Winternitz key. The reusable path uses a standard Pure
SLH-DSA-SHA2-128s key. Each spend reveals one verifier, its witness, and
the other leaf's 32-byte hash. Both paths use the same register leaf.
[Register Script](register-script.md) · [One-time verifier](one-time-wots.md) ·
[SLH-DSA verifier](slh-dsa-sha2-128s-script.md)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

One-time signatures can reduce the size of an ordinary spend. A wallet
may also need to replace a signed transaction, recover from a backup, or
spend a second payment sent to the same address. A stateless signing path
lets the wallet do so without producing a second signature under a
one-time key.

## Specification

### Output construction

Obtain independent signing material for the two branches. Generate a
fresh one-time key for each newly issued address. Let `W` be the
93-byte compact Winternitz program for its public commitment (profile
`0x0d`, 26 radix-32 chains and digit sum 543), and `F` the 199-byte
explicit-`SLICE` program for the FIPS 205 public key and context specified
in the companion BIP. A wallet may reuse the stateless key within the
signature scheme's usage bounds. [One-time key and program](one-time-wots.md) ·
[Exact FIPS program](slh-dsa-sha2-128s-script.md#script)

Use the register leaf version `v` for both leaves. The vectors use the
provisional value `0xe8`. In the following formulas, `||` means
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
| Stateless | FIPS stream item, `F`, `(v OR 1) \|\| w`, optional annex |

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

A signer MUST produce a signature under a given one-time key for at
most one distinct signing message over the entire lifetime of that key.
The unit of state is the one-time key, including uses at other outpoints
and in other copies of the wallet. Before signing, atomically and
durably mark the key spent; concurrent signers must share that decision.
A signer that cannot establish freshness MUST use the stateless path.
An interrupted signing attempt may burn the compact opportunity.

A wallet may retransmit an already stored signed transaction. An RBF
replacement that changes the digest, a new annex, a spend of a second
output at a reused address, or a new transaction after a reorganization
requires the stateless path once the one-time key has been used. A
rejected, unconfirmed or disconnected transaction never resets signing
state. A wallet restoring a backup with uncertain signing history may
reconstruct old public policies and use their stateless keys. It must
also prevent an address-derivation rollback from reissuing a retired
one-time key for a new output. [One-time signing rules](one-time-wots.md)

## Rationale

SHRINCS combines a tree of one-time keys with a stateless signer in
one signature scheme. This template commits to two existing verifier
programs in the Bitcoin output. It gives each one-time key one compact
signing opportunity. A wallet can use a standard FIPS 205 signer for
the other branch. Additional one-time branches require a different
tree. Each extra level traversed adds 32 control-block bytes and may
also increase the length prefix of the control block.
[SHRINCS specification](https://github.com/SHRINCS/shrincs-bip/blob/0dc3bf328c2e20527e726a8b09f76b4613740c7e/SHRINCS.md)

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

The Register Script equivalence theorem covers execution of either
authenticated leaf. The standard SLH-DSA transaction-binding theorem
applies to the unchanged stateless template. Lean checks both signed
paths in the published output, and the application tests check that
each proof and signature binds to its own leaf. One-time key
retirement remains a wallet requirement.
[Interpreter theorem](register-script.md#verification) ·
[Stateless leaf proofs](slh-dsa-sha2-128s-script.md#verification) ·
[Lean spend replay](lean/check_spends.py) · [Branch tests](demo/test_p2mr_hybrid_signatures.py)

## Reference Implementation and Test Vectors

The [reference demo](demo/p2mr_hybrid_signatures.py) and
[tests](demo/test_p2mr_hybrid_signatures.py) construct both scripts and
verify alternative witnesses for the same transaction spending the same
output. Its scriptPubKey is
`5220b3a77b9b8ca10497492b35378f02a65d85323decc1562eeae6b1a5a69f98169f`.
The control block for either leaf discloses its sibling's hash, so the
33-byte proof already included in each measurement covers both choices.
[Signed spend vectors](demo/vectors/p2mr_hybrid_spend.json)

| Path | Script bytes | Signature bytes | Witness bytes, no annex | Work units in vector | Work units available |
| --- | ---: | ---: | ---: | ---: | ---: |
| Compact one-time Winternitz | 93 | 432 | 580 | 592 | 2,976 |
| Pure SLH-DSA-SHA2-128s | 199 | 7,856 | 8,222 | 5,971 | 33,544 |

The 8,222-byte FIPS witness supplies 33,544 units without an annex,
covering the 7,701-unit upper bound. The recorded FIPS signature takes
1,920 rounds across 233 nonempty chains. Every valid one-time signature
takes `26 × 31 − 543 = 263` verification rounds.
[One-time verifier](one-time-wots.md) · [Hybrid spend tests](demo/test_p2mr_hybrid_signatures.py)
