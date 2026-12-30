# Transaction fields and streaming SHA-256 in RegScript

This opt-in extension draft lets a covenant inspect a selected input
or output. A vault can check output zero without supplying the rest
of the transaction in its witness or reconstructing the signature
message. A separate set of operations lets a script hash an ancestor
transaction in pieces. [Vault example and size estimates](web/editor/introspection.md#reading-transaction-fields-by-index)

## Scope and deployment

The [executable models](#verification) define the operations below.
The draft assigns no wire opcodes. The base assembler, verifier and
release proofs cover the [base language](register-script.md). A
future assignment in `0xda` must use a reserved `SUCCESS` encoding.
Before activation that marker can accept an entire leaf during
scanning. Wallets must wait for activation before relying on a check.

Apply the base destination and operand rules. Read the sources before
writing any destination. Prices below include dispatch and use
`U(n) = ceil(n / 8)`. Debit the executing input before doing priced
work. An insufficient balance fails that input. An input inspecting
many outputs may need an explicit `BUDGET`. Those outputs supply no
ticks. [Work accounting](register-script.md#work-accounting)

## Indexed transaction fields

`TXGET dst field [index]` reads the transaction being validated,
the previous outputs it spends, the current input index and the
presence of its annex. The current index selects an existing input.
The operation cannot read any other input's witness. The selected
field determines whether the index is present.

| Field | Index | Result |
| --- | --- | --- |
| `VERSION`, `LOCKTIME` | None | Four transaction bytes in wire order |
| `INPUT_COUNT`, `OUTPUT_COUNT` | None | Count as four little-endian bytes |
| `INPUT_INDEX` | None | Current index as four little-endian bytes |
| `HAS_ANNEX` | None | One byte, `01` if present, `00` otherwise |
| `INPUT_PREVOUT` | Input | 32-byte transaction ID in wire order followed by the four-byte little-endian output index |
| `INPUT_SEQUENCE` | Input | Four-byte little-endian sequence |
| `INPUT_AMOUNT`, `INPUT_SCRIPT` | Input | Amount or scriptPubKey of the spent output |
| `OUTPUT_AMOUNT`, `OUTPUT_SCRIPT` | Output | Amount or scriptPubKey of the new output |

Indices start at zero. Use a base
[word source](register-script.md#arithmetic-and-comparisons) interpreted
as an unsigned integer. An out-of-range index fails. Amounts are eight
little-endian bytes in satoshis. Use `UNPACK ... ule` to turn a count,
amount or index into an arithmetic word.

A script read returns raw bytes without the CompactSize prefix. An
empty script yields the empty string. A script longer than 520 bytes
fails that read, including a large `OP_RETURN` script or a legacy
script. Other selectors, including that output's amount, still work.
No selector implicitly hashes a large script.

For a result of `n` bytes, charge `1 + U(n)` ticks. The host should
index its already parsed transaction and spent outputs directly and
check a borrowed span's length before copying. Rescanning from the
start for each index could make a loop over outputs quadratic.
A host unable to supply validated data must report an operational
failure separately from a missing index.

## Example

Suppose `r6` holds the expected eight-byte wire amount and `r7` the
expected scriptPubKey. This fragment checks the first output.

```text
TXGET r8 OUTPUT_AMOUNT b0;
VERIFY_EQUAL r8 r6;
TXGET r8 OUTPUT_SCRIPT b0;
VERIFY_EQUAL r8 r7;
```

For a 34-byte script the two reads cost eight ticks together. The two
comparisons cost another eight ticks. The fragment leaves every other
output unconstrained. A single-input vault can also check `INPUT_COUNT`
against `01000000`. Otherwise two inputs could count the same payout.

## Streaming SHA-256

`SHA256STREAM` hashes a vector of segments in each call. A bridge can
hash an ancestor transaction longer than the 1,024-byte input limit
of one [HASH](register-script.md#op-hash). A script can also hash
several fields straight from registers without first joining them
into a 520-byte value.

| Operation | Result |
| --- | --- |
| `SHA256STREAM UPDATE dst state segments…` | The continuation after absorbing all segments |
| `SHA256STREAM FINALIZE dst state segments…` | The 32-byte SHA-256 digest after absorbing all segments and padding once |

Read the scalar `state` first. Resolve the
[vector](register-script.md#scalar-and-vector-sources) from left to
right using the same rules as `HASH`, including `pop(m0):N` in
oldest-to-newest order. Each call accepts up to 64 expanded segments
and 1,024 **new** bytes. The saved state and pending bytes are outside
that limit. An empty vector leaves the state unchanged on update and
finalizes the saved prefix on finalization. An empty scalar still
counts as one segment.

Write the destination after reading all operands. It can reuse the
state register. Keeping the state in a separate register allows
multiple finalizations with different suffixes.

### Candidate layout

Use a two-byte family `b` header and the ordinary counted vector.
The low seven bits of the state byte select the scalar source. Bit 7
selects `UPDATE` when clear and `FINALIZE` when set. The following
byte `q` counts encoded selectors, including one per group. Read exactly
`q` selector bytes, even when the instruction is skipped. A truncated
vector fails the scan.

```text
b0+dst  kind  state_with_mode  q  selectors…
```

This costs `4 + q` program bytes. For example, the operands after the
header for `SHA256STREAM FINALIZE r1 r0 r2 r3;` are `80 02 02 03`.
The draft leaves `kind` and the new constant IDs unassigned.

### State encoding

| Offset | Size | Contents |
| ---: | ---: | --- |
| 0 | 32 | Eight SHA-256 chaining words in order, each big-endian |
| 32 | 8 | Total byte count `c`, little-endian, including pending bytes |
| 40 | `c mod 64` | Pending bytes in input order |

Require exactly `40 + (c mod 64)` bytes and `c < 2^61`, so the bit
length fits in 64 bits. Both modes reject a new count at or above
that limit. Every state fits in 103 bytes.

Append the segments to the pending bytes, without lengths or delimiters.
Process all complete 64-byte blocks in order from the supplied chaining
words and increment `c` by the sum of the segment lengths. An update
saves the remaining bytes. Finalization appends `80` in hex, the
minimum number of zero bytes needed to reach 56 bytes modulo 64, then
`BE(8 × c, 8)` using the updated count. Process the resulting one or
two padding blocks and return the eight final words in big-endian order.

The format checks framing alone. A witness can supply arbitrary chaining
words. Start from the standard initial state or authenticate the entire
saved state for the intended prefix, including its count and pending
bytes. Scripts must also enforce field order, lengths and serialization.

### Initial and tagged states

The proposed `SPECSTR r0 SHA256IV;` loads the standard initial words
and a zero byte count. For a fixed tag, let `h = SHA256(tag)`. The
tagged starting state has processed the single block `h || h` without
padding. Its count is 64 and it has no pending bytes. Both starting
states occupy 40 bytes.

For example, given two ordered 32-byte child hashes in `r2` and `r3`:

```text
SPECSTR r0 TapBranchMidstate;
SHA256STREAM FINALIZE r1 r0 r2 r3;
```

With a one-byte constant ID this takes nine program bytes, the same as
`SPECSTR r0 TapBranch; HASH r1 32 r0 r0 r2 r3;`. The saved prefix
reduces the number of compression blocks from three to two. Existing
`SPECSTR` names such as `TapBranch` keep their 32-byte digest values.
Only common starting states need short IDs. A compiler can emit any
other authenticated 40-byte tag state with `CONST`.
[Hash continuation study](studies/hash-midstate.md#interface-choice)

### Proposed work

Use the [HASH accounting rules](register-script.md#work-accounting)
for vector traversal and compression. Let `m` be the expanded segment
count and `n` the sum of the incoming pending length and all new byte
lengths. Each call pays for the blocks it processes. A saved prefix
incurs no further compression charge. The following prices are draft
estimates pending native measurements.

| Operation | Ticks including dispatch |
| --- | --- |
| New 40-byte `SPECSTR` starting state | `1` |
| `SHA256STREAM UPDATE` | `1 + U(q) + 2 × U(m) + floor(n / 64)` |
| `SHA256STREAM FINALIZE` | `1 + U(q) + 2 × U(m) + ceil((n + 9) / 64)` |

For example, suppose `r1` contains 505 zero bytes.

```text
SPECSTR r0 SHA256IV;
SHA256STREAM UPDATE r0 r0 z256 z256 z8;
SHA256STREAM FINALIZE r0 r0 r1;
```

The update processes eight blocks and retains eight bytes. Finalization
processes eight more full blocks and one padding block. The instructions
cost 1, 12 and 13 ticks, for 26 ticks total before program entry.
The digest of these 1,025 zero bytes is
`c55b90509b8cb9bac53fbdddfc93d4e572685c509f1218423c43a5d6013bbd48`.

## Verification

[TxGet.lean](lean/RegScript/Extensions/TxGet.lean) uses the same
transaction types and wire encoders as the
[signature message](lean/RegScript/Transaction.lean).
`read_iff` checks the selected bytes, value bound and exact price.
The indexed-read theorems cover missing inputs and outputs. Vectors
exercise 520- and 521-byte scripts and the independent amount read.
The model specifies field values on a validated transaction. Host
indexing performance and integration with the bytecode scanner remain
open.

[StreamingSha.lean](lean/RegScript/Extensions/StreamingSha.lean)
proves the state size and encoding round trip, agreement across
arbitrary splits, padding costs and agreement with the existing
SHA-256 and tagged hash definitions. It runs both modes after the
header using the base vector reader. Tests cover grouped pops, the
segment and byte limits, a tagged branch, both sides of the 55/56-byte
padding boundary, malformed states and the 1,025-byte example above.
The model starts with the selected state already loaded. Constant ID
assignment, scanning and native integration remain open.

```sh
cd lean
lake build RegScript.Extensions.TxGet RegScript.Extensions.StreamingSha
```
