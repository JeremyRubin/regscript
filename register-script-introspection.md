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

A bridge can verify a serialized ancestor transaction longer than
the 1,024-byte input limit of one `HASH`. A script can also hash a
sequence of output amounts retrieved with `TXGET`. The operations
below keep a SHA-256 midstate and any pending bytes in an ordinary
register. They require no hidden state or changes to `HASH`, `CHAIN`
or `PATH`. [Hash continuation study](studies/hash-midstate.md#interface-choice)

| Operation | Result |
| --- | --- |
| `SHA256INIT dst` | The initial state with count zero and no pending bytes |
| `SHA256UPDATE dst state chunk` | The state after absorbing the next 0–520 bytes |
| `SHA256FINAL dst state` | The full 32-byte SHA-256 digest, with standard final padding |

Read `state` and `chunk` as scalar values. The destination can reuse
the state register. Keeping a copy allows a script to hash two
different suffixes after the same prefix.

### State encoding

| Offset | Size | Contents |
| ---: | ---: | --- |
| 0 | 32 | Eight SHA-256 chaining words in order, each big-endian |
| 32 | 8 | Total byte count `c`, little-endian, including pending bytes |
| 40 | `c mod 64` | Pending bytes in input order |

Require exactly `40 + (c mod 64)` bytes and `c < 2^61`, so the bit
length fits in 64 bits. Reject an update if the new count would reach
or exceed that limit. Every state fits in 103 bytes.

`SHA256INIT` writes the standard SHA-256 initial words. For an update,
append the chunk to the pending bytes, process all complete 64-byte
blocks in order from the supplied chaining words, increment `c` by
the chunk length and save the remaining bytes. For finalization,
append `80` in hex, the minimum number of zero bytes needed to reach
56 bytes modulo 64, then `BE(8 × c, 8)` to the pending bytes. Process
the resulting one or two blocks and return the eight final words in
big-endian order.

The state format checks framing alone. A script that needs the hash
of a particular message must start from `SHA256INIT` or authenticate
a saved state for its intended prefix, including the count and pending
bytes. A continuation supplied by the witness can contain arbitrary
chaining words. The digest commits to the concatenation, so scripts
must also enforce the field order, lengths and serialization.

### Work

Let `p` be the pending length before an operation and `n` the sum of
`p` and the chunk length for an update. The input pays to read and
write the state and for every compression block. Reusing a state
pays again for every subsequent update or finalization.

| Operation | Ticks including dispatch |
| --- | --- |
| `SHA256INIT` | `1 + U(40)` |
| `SHA256UPDATE` | `1 + U(40 + n) + floor(n / 64) + U(40 + (n mod 64))` |
| `SHA256FINAL` | `1 + U(40 + p) + ceil((p + 9) / 64) + U(32)` |

For example, suppose `r1` and `r2` contain 520 and 505 zero bytes.

```text
SHA256INIT r0;
SHA256UPDATE r0 r0 r1;
SHA256UPDATE r0 r0 r2;
SHA256FINAL r0 r0;
```

The updates each process eight blocks. They leave eight and one
pending bytes respectively. The four operations cost 6, 85, 85 and
12 ticks, for 188 ticks total. The digest is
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
proves the state size and encoding round trip, the result of splitting
an input at any byte, the number of padding blocks, and agreement
with [the existing SHA-256](lean/RegScript/Hash.lean). The model runs
the 1,025-byte example above, the empty message, both sides of the
55/56-byte padding boundary and several invalid encodings.

```sh
cd lean
lake build RegScript.Extensions.TxGet RegScript.Extensions.StreamingSha
```
