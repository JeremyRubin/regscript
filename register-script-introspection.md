# Transaction fields and streaming SHA-256 in RegScript

These rules form part of the [Register Script specification](register-script.md#specification)
for leaf `0xda`. A vault can check output zero without supplying the rest
of the transaction in its witness or reconstructing the signature
message. A script can also hash an ancestor transaction in pieces.
[Vault example and size estimates](web/editor/introspection.md#reading-transaction-fields-by-index)

## Execution

Apply the usual destination and operand rules. Read the sources before
writing any destination. Prices below include dispatch and use
`U(n) = ceil(n / 8)`. Debit the executing input before doing priced
work. An insufficient balance fails that input. An input inspecting
many outputs may need an explicit `BUDGET`. Those outputs supply no
ticks. [Work accounting](register-script.md#work-accounting)

## Encoding and scanning

All opcode and operand bytes here use hexadecimal notation. Use the
[scalar and vector selectors](register-script.md#scalar-and-vector-operands).
The low nibble `dst` selects a register or, where allowed, a push to
`m0`. A bank byte selects a declared bank numbered 0 through 63.

| Assembly | Bytes |
| --- | --- |
| `TRIM bank ALL` | `5f 80+bank` |
| `TRIM bank front back` | `5f bank front back` |
| `LOADPATH bank input` | `cf bank input` |
| `TXGET dst field [index]` | `d0+dst 40+field [index]` |
| [`SHA256STREAM`](#instruction-layout) | `10+dst width_count [code [state_with_mode [q]]] selectors…` |
| `JOIN dst [FRAMED] segments…` | `60+dst count_with_framing selectors…` |
| [`CHAIN`](#chain-inputs) | `e0+dst state_tag start end widths [q] selectors…` |
| `PATH TAPBRANCH dst node bank count` | `b0+dst 32 node bank count` |
| `SPECSTR dst id` | `d0+dst 30+tag` |

The scanner consumes the full encoding, including skipped instructions.
Truncation fails the scan. `bf 32` also fails the scan because this
fold requires a register destination. For `TXGET`, fields `00–05`
and `0d–0e` end at the field byte. Fields `06–0c` consume one more
byte for the index. Field `0f` is a structural `SUCCESS` marker.
For `SPECSTR`, encode IDs 0–6 directly and IDs 16–22 as tags 8–14.
Tags 7 and 15 signal `SUCCESS`.
Check scalar selectors, bank numbers and shapes,
the reserved `TRIM` bit and live counts only when executing.

A [structural `SUCCESS` marker](register-script.md#scan-for-success)
accepts the leaf before any instruction executes. Wallets should scan
the entire program before funding a policy. For example, a marker in
an unselected branch can bypass a fee limit in main.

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
| `0d` | `SPENDING_TOTAL` | None | Sum of the values of all spent outputs |
| `0e` | `TX_FEE` | None | `SPENDING_TOTAL` minus the sum of all new output values |

Indices start at zero. Use a
[word source](register-script.md#arithmetic-and-comparisons) interpreted
as an unsigned integer. An out-of-range index fails. Amounts are eight
little-endian bytes in satoshis and feed arithmetic directly.
Use `UNPACK ... ule` to zero-extend shorter fields such as counts,
indices and sequences to eight-byte words.

Use [`TIMELOCK`](register-script.md#timelocks) for a minimum delay
or maturity requirement. An equality check on `INPUT_SEQUENCE`
constrains every bit of the sequence. Reading `LOCKTIME` alone
does not check that the executing input has a nonfinal sequence.

A script read returns raw bytes without the CompactSize prefix. An
empty script yields the empty string. A script longer than 520 bytes
fails that read, including a large `OP_RETURN` script or a legacy
script. Other selectors, including that output's amount, still work.
No selector implicitly hashes a large script.

Every `TXGET` costs **one tick**. Dispatch covers the field lookup
and the copy, including an indexed read of a 520-byte script.
The host should index its parsed transaction and spent outputs
directly. Check a borrowed span's length before copying. Rescanning
from the start for each index could make a loop over outputs quadratic.
A host unable to supply validated data must report an operational
failure separately from a missing index.

### Transaction totals

`SPENDING_TOTAL` and `TX_FEE` cover the entire transaction. Count
every input regardless of script type, and every output even if its
script exceeds the cell limit. All inputs see the same totals under
any `SIGHASH` flags. The host supplies the checked values from
transaction validation. Share them across all input executions so
each read takes constant time.

The two reads take two bytes each. The seven-byte fragment spends
three execution ticks and leaves the total output value in `r2`.

```text
TXGET r0 SPENDING_TOTAL;
TXGET r1 TX_FEE;
SUB r2 r0 r1;
```

The [signed fee limit](https://jeremyrubin.github.io/regscript/playground.html?example=fee-limit)
checks that `100 × TX_FEE ≤ SPENDING_TOTAL`. It accepts a fee of
1,000 satoshis on inputs worth 100,000 satoshis. A fee limit alone
leaves the destinations unconstrained. This example also requires a
signature over the transaction.

## Example

Suppose `r6` holds the expected eight-byte wire amount and `r7` the
expected scriptPubKey. This fragment checks the first output.

```text
TXGET r8 OUTPUT_AMOUNT b0;
VERIFY_EQUAL r8 r6;
TXGET r8 OUTPUT_SCRIPT b0;
VERIFY_EQUAL r8 r7;
```

For a 34-byte script the two reads cost two ticks together. The two
comparisons cost another eight ticks. The fragment leaves every other
output unconstrained. A single-input vault can also check `INPUT_COUNT`
against `01000000`. Otherwise two inputs could count the same payout.

## Authenticated script paths

`TXGET r0 INPUT_LEAFHASH b0;` reads input zero's selected leaf hash.
`LOADPATH m0 b0;` loads its entire sibling path into a memory bank.
Both use the same host-authenticated selection. The input index can
refer to the executing input or another input in the transaction.
The C host serves `LOADPATH` using the private callback selector
`0x100`, outside the four-bit `TXGET` field space.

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
the script. `LOADPATH` supplies siblings from an authenticated input.
[Addressed `PATH`](register-script.md#op-path) reads siblings from
the witness, orders the children by index and encodes a fixed depth.

For a path of depth `d` followed only by front consumption, original
level `j` stays at physical slot `j`, byte offset `32 × j`. Its
ordinary `BREAD` age stays `d − 1 − j` until consumed. After folding
`k` levels, the next sibling is the front entry at original level
`k`. If the bank is exhausted, no slots remain readable.

For sizing, use the `PATH` work formula with a 128-byte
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

## CHAIN inputs

Two [addressed chain](register-script.md#op-chain) operands accept
special selectors in addition to ordinary scalar sources.

* For a register or witness state and at most six prefix selectors,
  encode `0x80 + 16 × q + state` and omit the separate count. The
  state is the register number or 15 for `witness`. Otherwise use the
  scalar selector or `ff` for `witness` and include the count.
  For either witness form, consume exactly `n` bytes
  from the witness stream, where `n` is the digest width. Consume the
  bytes even if the start already equals the end.
* A start byte in `31–3f` selects `r0[i]` through `r14[i]`. Read the
  single unsigned byte at the innermost active loop ordinal. A missing
  loop or out-of-bounds read fails execution. This selection is local
  to the start operand.

Read state and start before consuming the prefix or writing the
destination. For example, the WOTS+ loop of the [SLH-DSA
verifier](slh-dsa-sha2-128s-script.md) can consume each signature
element and its digit directly.

```text
REPEAT(0..=34) {
  CHAIN push(m0) witness r12[i] 15 4:16 r14 b0 r10 z3 i;
}
```

The instruction encodes as `ef df 3d 0f 6f 0e 10 0a 23 30`.
This saves a three-byte indexed `SLICE` and a two-byte `READ` when
their temporary registers are unused afterwards. Across seven layers
of 35 chains this removes 490 dispatches and leaves all chain rounds
unchanged. The [signed conformance check](demo/README.md#transaction-fields-and-hashing)
builds a fresh 157-byte program and tests both storage backends.

## Streaming SHA-256

Both modes take a vector. A bridge can hash a serialized ancestor
transaction in pieces. A script can also hash a vector of fields in
one call without building an intermediate string in a register.

| Operation | Result |
| --- | --- |
| `SHA256STREAM UPDATE dst state [FRAMED] segments…` | The continuation after absorbing all segments |
| `SHA256STREAM FINALIZE dst n state [FRAMED] segments…` | The first `n` bytes of the digest after padding once, for `1 ≤ n ≤ 32` |
| `JOIN dst [FRAMED] segments…` | The serialized vector, at most 520 bytes |

The literal `IV` (selector `20`, also spelled `z""`) starts a new stream.
Every state read from a register or bank must be a serialized context.
An empty register fails. Use `SPECSTR r0 SHA256IV;` to store a valid
initial context for dynamic selection. The spelling
`HASH r1 16 r2 r3;` abbreviates `SHA256STREAM FINALIZE r1 16 IV r2 r3;`.
They have identical bytes and execute the same instruction.

Read the state before resolving the [vector](register-script.md#scalar-and-vector-sources)
from left to right. Each call accepts up to 64 expanded segments of
at most 520 bytes each. There is no separate limit on the combined
input length. A full vector can absorb 33,280 payload bytes, plus
512 bytes of framing. Charge the blocks processed by this call.

An empty vector leaves the context unchanged on update and finalizes
the saved prefix on finalization. Write the destination after reading
all inputs. It can reuse the state register. A separate destination
lets several finalizations share a prefix.

### Framing

The default serialization concatenates the elements. `FRAMED` prefixes
**each expanded element** with its unsigned eight-byte little-endian byte
length. A grouped pop contributes one prefix per removed element in
oldest-to-newest order. An empty element contributes eight zero bytes.
An empty vector contributes nothing. The state, vector count, selector
bytes and call boundaries do not enter the message.

For example, if `r0` holds `61` and `r1` holds `6263`, these instructions
produce the same digest in `r3` and `r4`.

```text
JOIN r2 FRAMED r0 r1;
HASH r3 32 r2;
SHA256STREAM FINALIZE r4 32 IV FRAMED r0 r1;
```

The preimage is `0100000000000000 61 0200000000000000 6263`. Splitting
a framed stream between elements preserves the message. Splitting an
element into two changes its framing. Each call specifies framing
independently, so a protocol can also append raw fixed-width fields.

The eight-byte prefix matches the VM's `SIZE` result
and has a fixed cost in bytes. CompactSize would take one or three
bytes at these element sizes and can save compression blocks. Protocols
that require CompactSize can use `SIZE` and `PACKCOMPACT` with raw
segments. A framed transcript still needs an application-specific
domain and field order.

### Instruction layout

All code ranges below are hexadecimal. Let `q` count the encoded
selectors. A group counts once. For `JOIN`, bit 7 of the count byte
enables framing and the low seven bits give `q`.

```text
60+dst  count_with_framing  selectors…
10+dst  width_count  [code [state_with_mode [q]]]  selectors…
```

For SHA-256, the low five bits of `width_count` are `n − 1` for
finalization and must be zero for an update. Nonzero high three bits
select raw finalization from the IV with that many selectors. Otherwise
read a separate `code` byte.

| Code | Operation | Selector count |
| --- | --- | --- |
| `00`, `08–7f` | Raw finalization from IV | `code` |
| `80–c0` | Framed finalization from IV | `code & 127` |
| `01–06`, `c1–c6` | Explicit state, raw or framed respectively | `(code & 7) − 1` |
| `07`, `c7` | Explicit state, raw or framed respectively | Read `q` after the state byte, require `q ≥ 6` |
| `c8–ff` | Invalid during scanning | — |

For an explicit state, bit 7 selects finalization when set and update
when clear. The low seven bits select the state source. The scanner
rejects explicit `a0` (finalization from literal IV), a nonzero update
width field and a nonminimal long count. It consumes exactly `q`
selectors even in skipped instructions. Truncation fails the scan.
Execution enforces both the selector and expanded segment limits of 64.

| Assembly | Bytes |
| --- | --- |
| `SHA256STREAM FINALIZE r1 16 IV r2 r3;` | `11 4f 02 03` |
| `SHA256STREAM FINALIZE r1 16 IV FRAMED r2 r3;` | `11 0f 82 02 03` |
| `SHA256STREAM UPDATE r1 IV r2 r3;` | `11 00 03 20 02 03` |
| `SHA256STREAM FINALIZE r1 16 r0 r2 r3;` | `11 0f 03 80 02 03` |
| `SHA256STREAM FINALIZE r1 32 r0;` | `11 1f 01 80` |
| `JOIN r2 FRAMED r0 r1;` | `62 82 00 01` |

### State encoding

| Offset | Size | Contents |
| ---: | ---: | --- |
| 0 | 32 | Eight SHA-256 chaining words in order, each big-endian |
| 32 | 8 | Total byte count `c`, little-endian, including pending bytes |
| 40 | `c mod 64` | Pending bytes in input order |

Require exactly `40 + (c mod 64)` bytes and `c < 2^61`, so the bit
length fits in 64 bits. Both modes reject a new count at or above
that limit. Every state fits in 103 bytes.

Append the serialized vector to the pending bytes.
Process all complete 64-byte blocks in order from the supplied chaining
words and increment `c` by the number of appended bytes, including any prefixes. An update
saves the remaining bytes. Finalization appends `80` in hex, the
minimum number of zero bytes needed to reach 56 bytes modulo 64, then
`BE(8 × c, 8)` using the updated count. Process the resulting one or
two padding blocks. Take the requested prefix of the eight big-endian final words.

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
SHA256STREAM FINALIZE r1 32 r0 r2 r3;
```

These instructions take eight program bytes, the same as
`SPECSTR r0 TapBranch; HASH r1 32 r0 r0 r2 r3;`. The saved prefix
reduces the number of compression blocks from three to two.
`TapBranch` supplies the 32-byte digest of the tag, while
`TapBranchMidstate` supplies the state after hashing two copies of it.
Naming a common starting state with `SPECSTR` takes two bytes.
Embedding it with `CONST` takes 42 bytes but lets a script use any
tag without assigning it a consensus ID.
[Hash continuation study](studies/hash-midstate.md#interface-choice)

### Work accounting

Use the [work accounting rules](register-script.md#work-accounting)
for vector traversal and compression. Let `m` be the expanded segment
count and `n` the incoming pending length plus the serialized vector
length. Framing adds `8 × m` bytes. The `JOIN` output limit and copy
charge include those bytes. Each call pays for the blocks it processes.
A saved prefix incurs no further compression charge. The price is the
same with a portable or accelerated SHA-256 implementation.

| Operation | Ticks including dispatch |
| --- | --- |
| 40-byte `SPECSTR` starting state | `1` |
| `SHA256STREAM UPDATE` | `1 + U(q) + 2 × U(m) + floor(n / 64)` |
| `SHA256STREAM FINALIZE` | `1 + U(q) + 2 × U(m) + ceil((n + 9) / 64)` |

For example, suppose `r1` contains 505 zero bytes.

```text
SHA256STREAM UPDATE r0 IV z256 z256 z8;
SHA256STREAM FINALIZE r0 32 r0 r1;
```

The update processes eight blocks and retains eight bytes. Finalization
processes eight more full blocks and one padding block. The instructions
cost 12 and 13 ticks, for 25 ticks total before program entry.
The digest of these 1,025 zero bytes is
`c55b90509b8cb9bac53fbdddfc93d4e572685c509f1218423c43a5d6013bbd48`.

## Encoding rationale

The scanner can determine each instruction's length without reading
transaction data or executing the program. For example, the field
number alone tells it whether `TXGET` has an index. This saves an
index byte on transaction-wide reads such as `TX_FEE`. It also lets
the scanner skip an indexed read in an unselected branch even when
the index comes from a register.

`TRIM m0 ALL;` uses one spare bit in the bank byte. Overloading
`TRIM m0 b0 b0;` to mean “discard everything” would give literal and
computed zero counts different effects. The dedicated bit keeps
their effects identical and saves both count bytes on a full trim.

A SHA-256 digest width needs five bits. The remaining three bits can
hold a selector count from one through seven when finalizing a raw
message from the IV. Zero introduces a code byte so that an empty
message, a longer vector, framing or a saved state can use the same
instruction family. The [examples](#instruction-layout) show the
cost of each form.

## Verification

The [native verifier](interpreter/README.md#transaction-fields-and-hashing),
[Python interpreter](demo/README.md#transaction-fields-and-hashing)
and [playground](web/editor/reference.md#transaction-fields-and-hashing)
implement these layouts.

[TxGet.lean](lean/RegScript/Extensions/TxGet.lean) uses the same
transaction types and wire encoders as the
[signature message](lean/RegScript/Transaction.lean).
`read_iff` checks the selected bytes and the 520-byte bound.
For a transaction whose inputs cover the outputs and whose input sum
fits in 64 bits, `totals_eq` gives both amount words.
[`spending_sub_fee`](lean/RegScript/Extensions/Instructions.lean)
proves that subtracting the fee recovers the output sum without wrapping.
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
arbitrary splits, padding costs and agreement with the
SHA-256 and tagged hash definitions. It also proves that framed
serialization is injective for permitted elements and composes across
element boundaries. Both modes use the same segment reader. Tests cover grouped pops, the
segment and cumulative length limits, full-width vectors, a tagged branch, both sides of the 55/56-byte
padding boundary, malformed states and the 1,025-byte example above.

[Instructions.lean](lean/RegScript/Extensions/Instructions.lean)
implements the active reader and evaluator. The
[spend tests](lean/RegScript/ReleaseSpend.lean) combine these instructions
with branches, loops and work accounting. The chain cases include direct witness
reads, a zero-round result, invalid ordinals and exact funding.
The instruction framing proofs relate the scan to operand consumption on execution.
[Source.lean](lean/RegScript/Extensions/Source.lean) checks starting states,
vector joins, stream and branch handlers against Clang. The
[walker](lean/RegScript/Verifier/Source/PackedWalk.lean) and
[hash checks](lean/RegScript/Verifier/Source/Hash.lean) compare the
generated dispatch, scanner and `CHAIN` syntax with Clang.
[BankSource.lean](lean/RegScript/Extensions/BankSource.lean)
checks the bank and transaction handlers and proves bounds on the
ring arithmetic. The [whole-spend comparison](lean/README.md#replay-current-spend-fixtures)
includes direct `CHAIN` inputs and both raw and compact presentations of
the feature tour and signed fee limit. Returning early at a SUCCESS
marker fails the comparison even if the verifier accepts the spend.
See the
[proof boundaries](lean/PROOF_TRUST.md#extended-instructions) for the
host and machine-code assumptions.

Run the native and Python conformance cases, then check the models and
source proofs from the repository root.

```sh
make -C interpreter check
cd lean
lake build RegScript.ReleaseSpend RegScriptExtensionSource
lake env leanchecker RegScript.ReleaseSpend
lake env leanchecker RegScript.Extensions.Source
lake env leanchecker RegScript.Extensions.BankSource
```
