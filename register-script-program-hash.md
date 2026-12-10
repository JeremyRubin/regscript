# Hash-committed Register Script programs

Draft alternative to [OP_DECOMPRESS](register-script-compression.md).
Requires [P2MR Register Script](register-script.md).

## Commitment and witness

Assign a new P2MR leaf version `V_REGISTER_HASH`. A leaf of this version
contains the 32-byte SHA256 digest `H` of the exact Register Script
bytecode `P`. The wallet can construct the output before choosing a
witness encoding, and one signature authorizes the same program across
encodings.

```text
H = SHA256(P)
tapleaf_hash = TaggedHash("TapLeaf", V_REGISTER_HASH || 0x20 || H)
witness = [stream, encoded_program, H, control_block, optional annex]
```

`0x20` is the CompactSize encoding of 32. Apply BIP 360's annex,
control-block and Merkle-path rules at every path depth. After removing
the annex, require exactly four elements and a 32-byte `H`. Authenticate
the ordinary TapLeaf before reading `encoded_program`. Remove
`encoded_program` from the initial stack so that `stream` alone supplies
the Register Script witness stream. The serialized input witness and
the decoded program each have a 4,000,000-byte limit.
`SIGHASH` uses the authenticated `tapleaf_hash` above with the base
signature-site and annex rules. [BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation) ·
[Register Script signature rules](register-script.md#transaction-signatures)

| First byte | Remainder of the program item |
| --- | --- |
| `00` | Raw program bytes. The decoded size `D` is the length of the remainder. |
| `01` | `LE32(D)`, the frame exponent and the frame records from the framed compression draft. |

The item must contain a first byte. All other values fail. The framed
form uses the existing frame sizes, raw-record flag, independent LZ4
blocks and 16 KiB maximum match distance. It must produce exactly `D`
bytes and consume the entire item. The mode byte is witness framing.
An instruction-boundary `f4` in `P` retains its base `SUCCESS` meaning.
Additional decoder formats require consensus rules of their own.
[Frame format and LZ4 limits](register-script-compression.md#wire-format)

## Streaming verification

1. Initialize the work balance to `656 + 4W`, where `W` is the physical
   serialized witness size, including `H` and any annex. After checking
   `D`, reserve `ceil((D + 9) / 64)` units for SHA256. In framed mode,
   debit the existing frame index, expansion and sequence charges from
   the same balance. Reject any unaffordable charge before the associated
   work.
2. Hash `P` in decoded order, feeding each byte exactly once into an
   incremental SHA256 state. Use that same forward pass for the base
   structural scan. Hash all bytes, including operands the scan skips.
   If the scan finds `SUCCESS`, stop interpreting instructions and
   finish decoding, metering and hashing the entire item.
3. Compare the final SHA256 digest with `H`. Digest mismatch or malformed
   encoding fails the input. After equality, a scanned `SUCCESS`
   authorizes the input. Otherwise execute `P` from offset zero with the
   remaining work balance and the ordinary Register Script exit rules.

In framed mode, use the initial forward sweep and the existing logical
one-frame rule for execution and signature-site scans. The last frame,
if any, is still resident at the start of execution. Both `SIGSITE here`
forms use decoded instruction order and charge `ceil(D / 8)` for the
base layout sweep. Replaying frames costs the existing refill charges
and leaves the authentication hash untouched. A validator can borrow
raw frames from the witness and use one reusable buffer for compressed
frames, along with the frame index, interpreter scratch and SHA256 state.
[Frame visit and refill rules](register-script-compression.md#work-accounting) ·
[Base work accounting](register-script.md#work-accounting)

## Deterministic relay encoding

Consensus accepts any allowed encoding that verifies and fits its own
work balance. Relayers normalize each `V_REGISTER_HASH` input to a
single `encoded_program` for its `P`, preserving all other transaction
and witness bytes. The proposed profile builds a framed candidate at
exponent 14 as follows.

1. Reset the match table for each frame. Read each four-byte word as
   little-endian and map it to a 13-bit bucket using the high bits of
   `word * 2654435761` modulo `2^32`.
2. Walk left to right. At each legal match start, examine the eight
   most recent prior positions in the same bucket, newest first.
   Choose the longest legal match with an equal four-byte word, breaking
   ties in favor of the closest position. Emit it with the pending
   literals and index the skipped positions in order. If there is no
   match, index the position and advance one byte. A position is
   indexed once and is searchable only from later positions. Emit the
   final literal sequence with its unused match nibble set to zero.
3. Use a raw record if the compressed payload is at least as long as the
   frame. Select the complete framed item only if it is shorter than
   `00 || P`. The raw item wins a tie.

### Relay normalization

After authenticating the received TapLeaf, a relayer can feed the same
forward decode to SHA256 and the canonical encoder. Meter that decode
against the received witness's work balance. The encoder takes
successive 16 KiB ranges of decoded bytes, with a short final range if
needed. A larger incoming frame supplies several such ranges. The
relayer can discard the framed candidate as soon as it reaches the raw
item's size. If raw wins, the relayer can borrow the original raw bytes
or replay the incoming framed decode once to write the outgoing raw
item. This uses frame and encoder scratch plus storage for the outgoing
witness. Finish checking the received framing and digest before using
the result.
[Reference frame encoder](studies/stark/lookback/lz4.c)

Run consensus and ordinary policy checks on the normalized transaction
before mempool admission. Normalization preserves the txid, TapLeaf and
signature digests. It can change weight, feerate, the starting work
balance and refill charges. A shorter encoding can leave too little work
even if the original encoding verifies. Wallets fund the canonical form
before signing, including any required annex. If the normalized
transaction fails validation, it is ineligible for standard relay.

Store, announce and serve the normalized transaction under its actual
wtxid. This gives participating relayers one wtxid across alternate
program encodings when the rest of the transaction and witness match.
Standard wtxid relay identifies the exact serialization in each
announcement and response. [BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki)

### Block assembly

Miners can try other allowed encodings when assembling a block. They
revalidate the selected variant and use its witness in the block's
witness commitment. An optimized variant with a different wtxid can
reduce compact-block reconstruction hits at peers that hold the
canonical transaction.
[BIP 141](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki) ·
[BIP 152](https://github.com/bitcoin/bips/blob/master/bip-0152.mediawiki#specification-for-version-2)

## BIP 360 deployment

BIP 360 already authenticates the leaf item before applying the leaf
version's execution rules. A later soft fork can give a previously
unassigned version the rules above. Implementations can share the
ordinary P2MR authentication code and pass the authenticated digest and
remaining stack to the leaf handler. Wallets must wait for the new leaf
rules to activate before relying on them for authorization. The extra
digest costs 33 witness bytes relative to an otherwise identical
`OP_DECOMPRESS` witness.
[BIP 360 leaf-version dispatch](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

If BIP 360 includes these leaf rules at its initial activation, it
could instead reconstruct `TaggedHash("TapLeaf", v || CompactSize(D) ||
P)` directly while decoding. The witness could omit `H` and put the
encoded program in the leaf-item position. This saves the 33 bytes and
removes the separate program hash, with Merkle authentication occurring
after the bounded decode. That changes P2MR's leaf authentication rule
for `v`. Once BIP 360's literal-item rule is active, a later soft fork
cannot make such a witness open a root that existing P2MR validators
reject. Any initial BIP 360 rule for this format must still authenticate
the Merkle path for each accepted spend, including depth zero.

## Encoding example

Use `ee` as an illustrative version and let `P` be 32 bytes of `f4`.
Its raw item is `00 || P`. Its 16 KiB-framed item is
`01 20000000 0e 0b000000 1ff401000750f4f4f4f4f4`. The compressed block
emits one literal, a 26-byte distance-one match and five final literals.
The framed item is the canonical relay encoding for this program.

```text
H          = 20a91ad8fcd6885401862b502c6966d830ae1506dfc4e498723378b5529da2be
TapLeaf    = 1ce0badbd8a97655d5329dada260582c5a19c64ea8954348510c406adca32151
```

At depth zero with an empty stream and no annex, the raw and framed
witnesses weigh 71 and 59 WU. Both reach `SUCCESS` after authenticating
the same leaf. Changing the last literal of the compressed item to `f5`
still yields a well-formed block whose first instruction is `SUCCESS`.
That witness fails the digest check.
