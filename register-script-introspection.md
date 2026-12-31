# Transaction fields and streaming SHA-256 in RegScript

This opt-in extension draft lets a covenant inspect a selected input
or output. A vault can check output zero without supplying the rest
of the transaction in its witness or reconstructing the signature
message. A separate set of operations lets a script hash an ancestor
transaction in pieces. [Vault example and size estimates](web/editor/introspection.md#reading-transaction-fields-by-index)

## Scope and deployment

The [extended verifier](interpreter/README.md#extended-instructions)
and [Python interpreter](demo/README.md#running-the-proposed-packed-extensions)
implement the following experimental assignments. The playground
uses these assignments too. **The base language treats the new
headers and constant IDs as structural `SUCCESS` markers.** Encountering
one can authorize the whole script during scanning, even in unused
code. Never rely on these checks before activation. No activation is
specified here.

Apply the base destination and operand rules. Read the sources before
writing any destination. Prices below include dispatch and use
`U(n) = ceil(n / 8)`. Debit the executing input before doing priced
work. An insufficient balance fails that input. An input inspecting
many outputs may need an explicit `BUDGET`. Those outputs supply no
ticks. [Work accounting](register-script.md#work-accounting)

## Encoding and scanning

All opcode and operand bytes here use hexadecimal notation. Use the
[base selector encodings](register-script.md#scalar-and-vector-operands).
The low nibble `dst` selects a register or, where allowed, a push to
`m0`. A bank byte selects a declared bank numbered 0 through 63.

| Assembly | Bytes |
| --- | --- |
| `TRIM bank ALL` | `5f 80+bank` |
| `TRIM bank front back` | `5f bank front back` |
| `LOADPATH bank input` | `cf bank input` |
| `TXGET dst field [index]` | `b0+dst 30 field [index]` |
| `SHA256STREAM mode dst state segments…` | `b0+dst 31 state_with_mode q selectors…` |
| `PATH TAPBRANCH dst node bank count` | `b0+dst 32 node bank count` |
| `SPECSTR dst id` | `20+dst ff CompactSize(id)` |

The scanner consumes the full encoding, including skipped instructions.
Truncation fails the scan. `bf 32` also fails the scan because this
fold requires a register destination. A `TXGET` field above `0c` is
a structural `SUCCESS` marker, including `0d`, which is used only by
the host API for `LOADPATH`. Unassigned constant IDs keep the same
`SUCCESS` behavior. Check scalar selectors, bank numbers and shapes,
the reserved `TRIM` bit and live counts only when executing.

## Indexed transaction fields

`TXGET dst field [index]` reads the transaction being validated,
the previous outputs it spends, the current input index and the
presence of its annex. The current index selects an existing input.
A selected leaf hash is available after script-path authentication.
`TXGET` cannot read another input's witness arguments. The selected
field determines whether the index is present.

| Byte | Field | Index | Result |
| --- | --- | --- | --- |
| `00` | `VERSION` | None | Four transaction bytes in wire order |
| `01` | `LOCKTIME` | None | Four transaction bytes in wire order |
| `02` | `INPUT_COUNT` | None | Four-byte little-endian count |
| `03` | `OUTPUT_COUNT` | None | Four-byte little-endian count |
| `04` | `INPUT_INDEX` | None | Current index as four little-endian bytes |
| `05` | `HAS_ANNEX` | None | One byte, `01` if present, `00` otherwise |
| `06` | `INPUT_LEAFHASH` | Input | The selected 32-byte [TapLeaf hash](#authenticated-script-paths) |
| `07` | `INPUT_PREVOUT` | Input | 32-byte transaction ID in wire order followed by the four-byte little-endian output index |
| `08` | `INPUT_SEQUENCE` | Input | Four-byte little-endian sequence |
| `09` | `INPUT_AMOUNT` | Input | Amount of the spent output |
| `0a` | `INPUT_SCRIPT` | Input | ScriptPubKey of the spent output |
| `0b` | `OUTPUT_AMOUNT` | Output | Amount of the new output |
| `0c` | `OUTPUT_SCRIPT` | Output | ScriptPubKey of the new output |

Indices start at zero. Use a base
[word source](register-script.md#arithmetic-and-comparisons) interpreted
as an unsigned integer. An out-of-range index fails. Amounts are eight
little-endian bytes in satoshis. Use `UNPACK ... ule` to turn a count,
amount or index into an arithmetic word.

Use [`TIMELOCK`](register-script.md#timelocks) for a minimum delay
or maturity requirement. An equality check on `INPUT_SEQUENCE`
constrains every bit of the sequence. Reading `LOCKTIME` alone
does not check that the executing input has a nonfinal sequence.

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

## Authenticated script paths

`TXGET r0 INPUT_LEAFHASH b0;` reads input zero's selected leaf hash.
`LOADPATH m0 b0;` loads its entire sibling path into a memory bank.
Both use the same host-authenticated selection. The input index can
refer to the executing input or another input in the transaction.

After annex removal and commitment verification, the host exposes
the following data for each eligible input.

* For [P2MR](https://bips.dev/360/), use the TapLeaf hash of the
  authenticated program and the sibling bytes following the control
  byte. Apply the [raw-first rule](p2mr-program-compression.md) before
  choosing the program.
* For a [Taproot script-path spend](https://bips.dev/341/), use the
  selected TapLeaf hash and the siblings after the control byte and
  32-byte internal key. The fold ends at the script tree root. Checking
  the output key also requires the Taproot tweak.

An out-of-range index or an input without an authenticated script path
fails either operation. This includes Taproot key-path spends. A valid
depth-zero path has a leaf and no siblings. Retain the leaf hash and a
borrowed span of sibling bytes so repeated reads never rehash programs
or walk the tree.

Selection alone says nothing about which branch ran inside the selected
script. Each input must still pass its own spending rules. In particular,
two scripts can require each other's presence without requiring a
signature. A delegation policy must establish an independent source of
authority and bind the relevant subtree. A leaf that depends on its
siblings may authorize different actions under different parents.
[Scoped authorization and export rules](scoped-authorization-delegation.md#export-scope)

### LOADPATH

`LOADPATH bank input` takes a declared region and an unsigned word
source for the input index. Require a fixed-width `u256` bank with
capacity **at least 128**, even for a path of depth zero. Check the
selected input, bank shape, capacity and funding before writing.

Replace the entire live range, even if the bank is full or a previous
fold left siblings behind. For depth `d` (0 through 128), start at
slot zero and copy the `32 × d` sibling bytes in leaf-to-root order
in one contiguous copy. Make exactly `d` entries live and leave
cursor ages unchanged. A depth-zero load empties the bank without
copying any bytes.

Reducing the live count makes trailing slots inaccessible without
clearing their contents. Growing the live range requires writing
each new entry before making it readable. The path copy supplies all
those bytes. No separate clearing pass is needed.

`EMPTY u256 m0[128];` reserves the minimum 4,096 bytes. Larger banks
retain their capacity for scratch use. A subsequent load discards
any scratch entries along with the previous path.
`COUNT r1 m0;` immediately after loading gives the depth as a word.
The load costs `1 + U(32 × d)` ticks including dispatch.

### PATH TAPBRANCH

`PATH TAPBRANCH dst node bank count` takes a register destination,
a 32-byte scalar node, a fixed-width `u256` bank and an unsigned word
count. Read both sources before changing the bank. Require the count
`k` to be at most 128 and at most the live count. Debit before hashing.
Consume the oldest `k` entries in order. For each sibling, put the
lexicographically smaller 32-byte value first and compute the
`TapBranch` tagged hash of the pair. Write the final node to `dst`.
A zero count copies the starting node and consumes nothing.

The fold can use any bank of this shape, including one populated by
the script. Only `LOADPATH` obtains data from a transaction. The
existing [addressed PATH](register-script.md#op-path) keeps its
witness source, index ordering, static depth and encoding.

For a path of depth `d` followed only by front consumption, original
level `j` stays at physical slot `j`, byte offset `32 × j`. Its
ordinary `BREAD` age stays `d − 1 − j` until consumed. After folding
`k` levels, the next sibling is the front entry at original level
`k`. If the bank is exhausted, no slots remain readable.

For sizing, use the existing `PATH` work formula with a 128-byte
logical parent preimage (two copies of the tag digest and two children)
and no initial leaf hash. This costs `2 + U(2 + k) + 4 × k` ticks
including dispatch. A precomputed tag state can save one compression
per level. See the [native measurements](studies/pricing/extensions.md).

### Replacing an authenticated subtree

Declare `EMPTY u256 m0[128];` before main. Suppose `r1` holds the
number of levels up to the target, `r2` the expected subtree root
and `r5` its replacement. The comparison after the first fold
checks that the selected path passes through the target. The second
fold reuses the remaining siblings.

```text
TXGET r0 INPUT_LEAFHASH b0;
LOADPATH m0 b0;
PATH TAPBRANCH r3 r0 m0 r1;
VERIFY_EQUAL r3 r2;
COUNT r4 m0;
PATH TAPBRANCH r3 r5 m0 r4;
```

For P2MR, `r3` now holds the proposed new root. A covenant must still
check the output script and value. Neither fold requires a loop in the
program or space for a second path.

## TRIM

`TRIM bank front back` discards the oldest `front` entries and the
newest `back` entries of any memory bank. `TRIM bank ALL` empties it,
including when it is already empty. Both forms cost one dispatch tick.

The byte after the `5f` header selects the bank in bits 0–5.
Bit 6 is reserved and must be zero. Bit 7 selects `ALL`. When set,
the instruction ends at the region byte. When clear, two
[scalar selectors](register-script.md#scalar-and-vector-operands)
follow for the front and back counts.

| Assembly | Operand bytes (hex) | Effect |
| --- | --- | --- |
| `TRIM m0 ALL;` | `80` | Discard every entry |
| `TRIM m63 ALL;` | `bf` | Discard every entry in bank 63 |
| `TRIM m0 b0 b0;` | `00 10 10` | Keep every entry |
| `TRIM m0 b2 b3;` | `00 12 13` | Discard the oldest two and newest three |
| `TRIM m0 r0 r1;` | `00 00 01` | Keep every entry if both registers hold zero words |

For the counted form, read both unsigned word sources before changing
the bank. Literal and computed counts have identical semantics.
For live count `n`, fail if `front > n` or `back > n − front`. Keep
the remaining entries in order.

Both forms preserve capacity and cursor ages. A ring implementation can
advance the start by `front` modulo capacity and reduce the count by
both amounts for a counted trim. When either form empties the bank,
set the start and count to zero. No payload or slot length needs clearing.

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
of at most 520 bytes each. There is no separate limit on their combined
length. A full vector can absorb 33,280 new bytes in one instruction.
The meter charges for the blocks actually processed. An empty vector leaves the state unchanged on update and
finalizes the saved prefix on finalization. An empty scalar still
counts as one segment.

Write the destination after reading all operands. It can reuse the
state register. Keeping the state in a separate register allows
multiple finalizations with different suffixes.

### Instruction layout

Use a two-byte family `b` header and the ordinary counted vector.
The low seven bits of the state byte select the scalar source. Bit 7
selects `UPDATE` when clear and `FINALIZE` when set. The following
byte `q` counts encoded selectors, including one per group. Read exactly
`q` selector bytes, even when the instruction is skipped. A truncated
vector fails the scan.

```text
b0+dst  31  state_with_mode  q  selectors…
```

This costs `4 + q` program bytes. For example, the operands after the
header for `SHA256STREAM FINALIZE r1 r0 r2 r3;` are `80 02 02 03`.
The full instruction is `b1 31 80 02 02 03`.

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

`SPECSTR r0 SHA256IV;` loads the standard initial words
and a zero byte count. For a fixed tag, let `h = SHA256(tag)`. The
tagged starting state has processed the single block `h || h` without
padding. Its count is 64 and it has no pending bytes. Both starting
states occupy 40 bytes.

| Constant ID (decimal) | Name |
| ---: | --- |
| 16 | `SHA256IV` |
| 17 | `TapLeafMidstate` |
| 18 | `TapBranchMidstate` |
| 19 | `TapSighashMidstate` |
| 20 | `TapTweakMidstate` |
| 21 | `BIP0340/challengeMidstate` |
| 22 | `RegisterScript/BIP340SCHNORR/expandMidstate` |

For example, this hashes two ordered 32-byte child hashes in `r2` and `r3`.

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

### Work accounting

Use the [HASH accounting rules](register-script.md#work-accounting)
for vector traversal and compression. Let `m` be the expanded segment
count and `n` the sum of the incoming pending length and all new byte
lengths. Each call pays for the blocks it processes. A saved prefix
incurs no further compression charge. These prices apply to the extended
interpreter, including when the implementation uses portable SHA-256.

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
The model specifies field values on a validated transaction. The host supplies the
index and authenticates its data against the spending transaction.

[TapPath.lean](lean/RegScript/Extensions/TapPath.lean) models the
authenticated host data as a leaf and up to 128 siblings. It checks
replacement of the live range, the copy bound, stable positions and
agreement of split folds with the host Merkle root. Fixtures cover
empty and full paths, oversized and undersized banks, funding and
subtree replacement. The model assumes the host has
authenticated the selected path. The native verifier uses one copy
for a nonempty path and relies on the same host guarantee.

[Trim.lean](lean/RegScript/Extensions/Trim.lean) proves the zero-count
rule and retention of the middle entries. It also proves that `ALL`
empties the selected bank and consumes only the region byte after the
header. Operand tests cover both forms, the reserved bit, reads from
the target bank, excessive counts, truncation and insufficient funding.

[StreamingSha.lean](lean/RegScript/Extensions/StreamingSha.lean)
proves the state size and encoding round trip, agreement across
arbitrary splits, padding costs and agreement with the existing
SHA-256 and tagged hash definitions. It runs both modes after the
header using the base vector reader. Tests cover grouped pops, the
segment and cumulative length limits, full-width vectors, a tagged branch, both sides of the 55/56-byte
padding boundary, malformed states and the 1,025-byte example above.

[Instructions.lean](lean/RegScript/Extensions/Instructions.lean)
runs programs mixing the base instructions and these operations with
the same control flow and meter. Its framing proofs relate the scan
to operand consumption on execution. [Source.lean](lean/RegScript/Extensions/Source.lean)
checks the generated dispatch, scanner, starting state lookup and hash
handlers against Clang. [BankSource.lean](lean/RegScript/Extensions/BankSource.lean)
checks the bank and transaction handlers and proves bounds on the
ring arithmetic. See the [proof boundaries](lean/PROOF_TRUST.md#extended-instructions)
for the host and machine-code assumptions.

Run the native and Python conformance cases, then check the models and
source proofs from the repository root.

```sh
make -C interpreter check-extensions
cd lean
lake build RegScript.Extensions.Instructions RegScriptExtensionSource
lake env leanchecker RegScript.Extensions.Instructions
lake env leanchecker RegScript.Extensions.Source
lake env leanchecker RegScript.Extensions.BankSource
```
