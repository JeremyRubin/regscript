```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Push the P2MR Script-Path Signature Hash
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

> **Historical design study.** The candidate suite uses [Register Script](../register-script.md).

## Abstract

This proposal defines `OP_PUSHSIGHASH` for an activated P2MR Compressed
Tapleaf. It consumes a BIP 341 signature-hash type and pushes the
corresponding 32-byte BIP 341/342 Script-path `TapSighash` digest for the
current input. It performs no signature check and adds no field to the
signature message. Its opcode byte and final work charge remain unassigned.

## Copyright

This BIP is licensed under BSD-3-Clause.

## Motivation

A Script-implemented signature verifier needs a transaction-bound message.
Pushing the existing Script-path digest gives different verifier designs
one common transaction-binding primitive. A verifier can pass it as one
raw segment to [`OP_SHA256V`](sha256v.md) for the FIPS 205 `H_msg`
construction, then use [`OP_UNPACK`](unpack.md) to inspect selected
digest bits. A different protocol can hash it with explicitly supplied
salt or context segments before unpacking. The digest itself is unmodified;
this proposal adds no raw concatenation operation or extra signature
message field.

## Specification

### Scope and activation

The rule applies only to a separately activated P2MR `V_COMPRESSED` leaf,
as defined by [Compressed Tapleaf](compressed-tapleaf.md). This proposal
assigns no BIP number, leaf version, opcode byte, or activation height.
Deployment must assign an unused `OP_SUCCESSx` byte and remove it from
unconditional-success processing for this leaf version. A parsed but
unexecuted occurrence occupies one decoded opcode position but does not
inspect the stack or debit work. P2TR and other P2MR leaf versions retain
their rules.

### Stack behavior

Immediately before execution, the main stack is `... hash_type`.
Interpret `hash_type` as a minimally encoded, nonnegative, signed-magnitude
ScriptNum of at most two bytes. Its numeric value must be one of
`0x00`, `0x01`, `0x02`, `0x03`, `0x81`, `0x82`, or `0x83`, as defined by
[BIP 341][bip341]. For example, `0x00` is the empty byte string and
`0x81` is encoded as bytes `81 00`; the one-byte item `81` is negative.
These encoding checks apply independently of relay policy. An undefined
type, negative or nonminimal encoding, or missing stack item fails.

Let `e` be the exact encoded Script item authenticated by this P2MR
control block and let `v` be its `V_COMPRESSED` leaf version. Compute

```text
leaf_hash   = hash_TapLeaf(v || CompactSize(len(e)) || e)
codesep_pos = position of last executed OP_CODESEPARATOR, or 0xffffffff
M           = hash_TapSighash(
                0x00 || SigMsg(hash_type, 1)
                || leaf_hash || 0x00 || LE32(codesep_pos))
```

The leading `0x00` is the BIP 341 epoch; the later `0x00` is the
[BIP 342][bip342] key version. `SigMsg(hash_type, 1)` uses BIP 341's
defined fields and `ext_flag = 1`, so `spend_type` equals
`2 + annex_present`. `SIGHASH_SINGLE` fails when the corresponding output
is absent. `SIGHASH_ANYONECANPAY`, `SIGHASH_NONE`, and `SIGHASH_SINGLE`
retain their BIP 341 commitment scopes. An annex, if present, is committed
by the existing BIP 341 rule.

The `codesep_pos` is the zero-based logical opcode position in expanded
Script `s`, not a byte offset in `e`. Every parsed opcode advances the
position, including one in a branch that does not execute. Each expanded
copy has its own positions, while only an *executed* `OP_CODESEPARATOR`
updates `codesep_pos`. A multi-byte data push counts as one opcode.

Consume `hash_type` and push the raw 32-byte `M`. The altstack is
unaffected. No numeric digit conversion, comparison, salt, or
protocol-specific hash is performed. Re-encoding `e`, even to the same
expanded Script, changes `leaf_hash` and generally changes `M`.

### Work debit

The opcode draws from the [shared work counter](resource-accounting.md)
initialized to `50 + w`, where `w` is the serialized size of this input's
physical witness. The **illustrative** debit is 25 units per executed
call. Validate the type, relevant transaction context, and remaining
budget before computing `M`. Every executed call pays 25 units, including
repeated calls that an implementation serves from a cache.

The 25-unit model assumes transaction-wide BIP 341 subhashes are reused
and the TapLeaf hash and annex hash computed for spend validation are
retained. An implementation that rehashes the encoded Script or full
transaction for each occurrence can take substantially more time.
Cold- and warm-cache full-node benchmarks, all hash types, and repeated
calls are required before setting a consensus tariff.

## Rationale

This opcode exposes the existing digest directly, leaving protocol
separation to the verifier. `OP_SHA256V` can hash a 32-byte `M` with
explicit salt or context segments; `OP_UNPACK` can turn the resulting
packed digest into numeric symbols. A Script that needs a separate
per-signature salt can supply it without redefining BIP 341's annex or
extension message.

## Security Considerations

This operation exposes the raw transaction digest to Script. A Script may
compare it, hash it, retain copies, or use it with witness-supplied data.
The absence of a byte-string concatenation opcode is not a proof that
the combined language cannot realize transaction introspection or
`OP_CAT`-like effects. Any such claim needs adversarial composition
analysis across the complete opcode set.

This opcode does not verify that a signer authorized `M`; the surrounding
Script must enforce its own signature or proof. A Script requiring a
particular transaction commitment scope must fix or check `hash_type`.
The usual BIP 341 omissions under `SIGHASH_NONE`, `SIGHASH_SINGLE`, and
`SIGHASH_ANYONECANPAY` remain. Protocols that derive a public root from
the same signature being produced must separately analyze fixed points.

## Backward Compatibility

Unknown P2MR leaf versions retain their pre-activation treatment. This
opcode changes no transaction or block serialization and does not affect
ordinary P2TR signature checks. Wallets must not fund outputs relying
on it until both the compressed leaf and opcode semantics are active.

## Reference Implementation and Test Vectors

The [Python model](../demo/script_vm.py) implements all seven defined hash
types, the encoded TapLeaf commitment, annex handling, and expanded
`OP_CODESEPARATOR` positions. The [model tests](../demo/test_script_vm.py)
compare its result to an independent BIP 341/342 preimage calculation.

The [Compressed Tapleaf spend test](../demo/test_compact_alternatives.py)
obtains this digest through `OP_PUSHSIGHASH` when verifying a signed
P2MR transaction. The model uses provisional values `c3` for the opcode
and `c2` for the leaf version. Consensus vectors must also cover
invalid hash types, nonminimal ScriptNums, a missing `SIGHASH_SINGLE`
output, annex changes, multiple code separators, unexecuted branches,
re-encodings, and budget exhaustion.

[bip341]: ../../bip-0341.mediawiki
[bip342]: ../../bip-0342.mediawiki
