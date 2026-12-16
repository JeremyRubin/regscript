```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: P2MR Register Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

This BIP defines Register Script, a spending language for a new
Pay-to-Merkle-Root (P2MR) leaf version. Wallets can use one instruction
set to verify different signature schemes, including post-quantum
schemes. A 197-byte program verifies a standard 7,856-byte
SLH-DSA-SHA2-128s signature on the transaction digest. A signed variant
adds a block-height check in three more program bytes.

Programs read witness bytes in order and use registers and declared
banks for intermediate values. Counted loops and shared routines let
them reuse code. Nodes charge verification to a budget shared by the
transaction's Register Script inputs. A block limits how much work its
transactions can reserve.

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

BIP 360 defines an output that commits to a tree of spending programs.
Tapscript's signature opcodes use BIP 340 Schnorr with 32-byte public keys.
With Register Script, a wallet can put a hash-based verifier in a leaf.
A wallet might normally sign with a one-time Winternitz key and keep a
reusable SLH-DSA key for transaction replacement or backup recovery.
Both paths use the same leaf version. Other signature verifiers can use
it if they fit the instruction set and resource limits.
[BIP 360](https://bips.dev/360/) · [BIP 342 signature opcodes](https://bips.dev/342/#rules-for-signature-opcodes) ·
[Two-branch wallet policy](p2mr-hybrid-signatures.md)

SLH-DSA verification repeatedly advances hash chains and combines
sibling hashes to compute Merkle roots. Counted loops encode the repeated
instructions once. Named registers let each round read the public seed
and update the current digest directly. The verifier reads the standard
signature in order from one witness stream. The complete witness in the
signed depth-one example takes 8,220 bytes without an annex.
[Hashing and Merkle paths](#hashing-and-merkle-paths) ·
[SLH-DSA example](slh-dsa-sha2-128s-script.md#test-vector-and-reference-implementation) ·
[Signed timelock examples](#signed-spending-policy-examples)

A short program can describe a large number of hash operations. Nodes
check the storage declarations against a fixed memory limit and charge
for the decoded program size and the work its instructions perform.
RegScript inputs share the transaction's reserved work. A block-wide
limit bounds the sum of those reservations.
[Storage and routine rules](#declared-deques-and-shared-code) ·
[Work accounting](#work-accounting)

## Specification

### Entry and exit

The provisional leaf version for Register Script is `0xda`.

BIP 360 version 0.13.0 executes depth-zero leaves. At every path depth,
check the selected leaf against the spent output and apply the rules for
its leaf version. At depth zero, the output root is the TapLeaf hash.
[BIP 360 depth-zero execution](https://github.com/bitcoin/bips/pull/2388)

The witness for a register leaf contains these items in order.

1. The **witness stream** holds the bytes the program will read.
2. The **program** holds the code the output commits to. The TapLeaf
   hash covers the leaf version, the CompactSize length, and those bytes.
3. The **control block** begins with the leaf version OR 1 and contains
   zero through 128 sibling hashes of 32 bytes each. At depth zero, it
   is the single byte `db`.
4. An optional **annex** follows the control block.

After annex removal, require exactly three items. Encode an empty stream
with a zero length byte. Start reading at byte zero and advance the stream
position on each read. Reject a read past the end or a value over 520
bytes. The entire serialized input witness is limited to 4,000,000 bytes,
including the item count and every element length prefix.

After checking the commitment, read the bank declarations and routine
sizes. Scan each routine and then the main program. A `SUCCESS` marker
in main accepts the spend immediately. Otherwise, run main. Reject the
spend if a check fails, an operand is invalid, a value is unavailable,
or a charge exceeds the remaining budget. At normal exit, the program
must have read the entire stream. Registers and banks may still hold
values. Use `VERIFY` or another checking instruction to enforce a
condition computed by the program.

An empty directory and main encode as `00 00`. With an empty stream at
depth zero the complete witness is `03 00 02 00 00 01 db`. It spends
one entry tick and leaves 683 in a single-input transaction using the
default contribution.

### Encoding and operands

The high nibble of the first byte selects an instruction family. The low
nibble names a destination, except where specified otherwise. Destinations
`0` through `e` select the corresponding register and `f` pushes a result.
In the instruction tables, `?` denotes the low nibble of the first
byte and the other digits are hexadecimal. When a row lists several
encodings, they correspond to the instructions in the order shown.
Family `b` uses a second byte to select an operation. In that family,
instructions with a fixed header use low nibble zero. Their encodings
with a nonzero low nibble follow the structural scan table. Instructions that
return a byte string write it to the selected destination. Each
operand occupies one byte unless designated as a byte string,
CompactSize or vector.
CompactSize always uses its shortest encoding. Operands and nested
code ranges must fit inside their immediately enclosing program or body.

A scalar source is a one-byte selector.

| Selector | Value |
| --- | --- |
| `00–0e` | Contents of the named register |
| `10–1f` | One byte whose unsigned value is the selector minus `0x10` |
| `20–2f` | A string of zero bytes of length selector minus `0x20` |
| `30` | Innermost active loop ordinal as one unsigned byte |
| `40–7f` | Indexed value from bank 0–7, as defined in [Bank instructions and operands](#bank-instructions-and-operands) |

An ordinal requires an active loop. Selector `10` returns the single
byte `00` and selector `20` returns the empty string. Unlisted scalar
selectors fail. Numeric positions interpret these selectors as described
in [Arithmetic and comparisons](#arithmetic-and-comparisons). The 197-byte SLH-DSA profile uses an explicit `SLICE`
for its Winternitz digits.

A **vector** is a count `q` from 0 to 64 followed by `q` selectors.
Process them in order. A scalar selector contributes one segment. Vector
selectors `80–bf` remove the top `selector − 0x80 + 1` result-stack values
and contribute those segments in oldest-to-newest order. Each group is
removed before processing the next selector. The expanded list may
contain at most 64 segments.

In the following definitions `||` concatenates byte strings.
`BE(x,n)` encodes an unsigned integer in exactly `n` big-endian bytes
and fails on overflow. Unsigned byte-string operands are interpreted
big-endian, with the empty string representing zero. Bit offsets count
from the most significant bit of the first byte. Arithmetic on offsets,
lengths, widths, counts, and work balances is exact.

### Scan for SUCCESS

Starting at the first byte of each code body, read instructions in wire
order. The following encodings at an instruction boundary are reserved
as `SUCCESS`. All ranges are inclusive and hexadecimal.

| First byte | Second byte | Reserved symbols |
| --- | --- | --- |
| `20–2f`, `80–8f`, or `f0–ff` | None required | 48 headers in unused primary families |
| `51–5f` or `cf` | None required | 16 unused headers in the `REPEAT` and `VERIFY_EQUAL` families |
| `b0–bf` | `0c–0d`, `0f–10`, `16–1a`, `21–22`, `30–3d`, or `a7–ff` | Unassigned operation bytes, each with all 16 destination encodings |
| `b1–bf` | `11–14`, `1b–1f`, or `23` | 150 unused destination encodings of operations that require zero |

A marker in a routine definition fails validation. On reading a complete
marker in main, stop scanning immediately. The remaining
bytes may have any value. No instructions execute, and the normal exit
checks do not apply. An unassigned curve ID in `b0 23 00 CompactSize(id)`
is also a complete marker, including in an unselected body. A nonzero
width after `b0 23` frames exactly six fields of that width as data. If
a family `b` header is the final byte of a code body, the missing
operation byte causes the scan to fail.

For every preceding instruction, use its wire layout in the tables
below to locate the next boundary. Consume fixed-width operands, vector
selector bytes and length-prefixed literals as data. CompactSize lengths
must use their shortest encoding. Each operand and code body must fit
within its enclosing byte range. A truncated field or an out-of-bounds
length fails validation at that point.

For `IF`, read the condition selector and both lengths and check that
both bodies fit. Scan the true body first, then the false body. For
`REPEAT`, check that the declared body fits and scan it once, regardless
of its last ordinal. Resume after the bodies unless the scan has terminated.
On descent, at most 32 `IF` bodies and four `REPEAT` bodies may enclose
the current scan position. These limits also apply in unselected arms.

The destination nibble forms part of the instruction header. For
example, `b1 13` is a complete marker, while `b0 13` encodes `VERIFY`
and requires a scalar source byte. Even when that source byte is `f0`,
the scan consumes it as an operand. The scan checks framing. Operand
values, register and stack contents, witness reads, and other execution
requirements are checked only when an instruction executes.

### Declared deques and shared code

The unified leaf uses the ordinary witness framing, register file, stream,
signature context, hash functions and work balance. It starts with empty
registers, the live bank entries declared below, curve P-521 and signature site `ffffffff`. Its program
has the following wire layout. The first byte is a flags-and-count byte.
All following directory integers use shortest-form unsigned LEB128 in the uint32 range.

```text
bank_count | (has_contribution << 7)      # one byte
    if has_contribution: contribution_CU
    (width_code, slot_count) × bank_count
routine_count
    body_size × routine_count
    raw bodies in directory order
main instruction bytes through end of program
```

The low seven bits give the bank count. Bit 7 commits an explicit compute
contribution from 0 through 4,000,000 CU. When clear, use the physical
witness default defined below. The remainder of the directory follows the
optional contribution. Bank IDs and routine IDs start at zero, in declaration order. Accept
0–64 banks and 0–255 routines. Require every slot count and the first routine size, if present, to
be positive. The sum of the sizes must fit the bytes remaining after the
size vector. A positive size consumes the next contiguous body. A zero
size inherits the preceding ID’s resolved body range and scan summary,
consuming no body bytes. Consecutive zeros inherit the same body. Each
ID has its own entry in the BATCH arity table. Main may be empty. Program `00 00` is an empty
unified program. Debit one tick per declared bank and per routine.

The width code also selects the initial live count. `BANK` starts empty.
`ARRAY` adds 2,048 to the same width code and starts with all declared
slots live. Both support the same bank instructions.

| Wire width code | Assembly | Initial value in each live slot | Bytes reserved per slot |
| --- | --- | --- | ---: |
| 1–520 | `BANK bN w:cap` | No live slots | `w` |
| 521–1040 | `BANK bN varW:cap` | No live slots | `W + 2` |
| 2049–2568 | `ARRAY bN w:cap` | `w` zero bytes | `w` |
| 2569–3088 | `ARRAY bN varW:cap` | Empty byte string | `W + 2` |

All other width codes fail. Fixed-width entries must have exactly the
declared width. Variable-width entries accept zero through their maximum
width, inclusive. Initializing the live prefix incurs the ordinary
declaration charge and no per-slot execution charge. A zero-backed
allocation encodes both kinds of initial value. The total of `slot_count × bytes_per_slot`
across all banks must be at most **520,000 bytes**. Each variable-length
slot reserves a two-byte length and space for its maximum value. A bank
cannot borrow spare capacity from another bank. Descriptors, the fifteen
ordinary registers and bounded control state are additional fixed costs.
Only live entries are readable. No initialization of unused payload bytes
is required. Successful ordinary exit requires an exhausted witness stream.
Banks and registers can retain values at exit.

#### Bank instructions and operands

Each bank holds an ordered sequence. Age zero denotes the newest live
entry. `PUSH` appends and fails at capacity. `WRITE` appends, first
discarding the oldest entry if full. `POP` removes and returns the
newest, and `POPFRONT` removes and returns the oldest. Both fail on an
empty bank. An eviction is permanent, including after a subsequent pop.
`BREAD` returns a copy at the requested age. `BWRITE` replaces the value
at the same age, preserving count and order. Both require a live entry.
The replacement must satisfy the declared width. `COUNT` returns the live
count as an eight-byte word.

| Short encoding | Extended encoding | Operation |
| --- | --- | --- |
| `bR (40+b) age` | `bR a0 bank age` | `BREAD R, bank, age` |
| `bR (50+b)` | `bR a1 bank` | `WRITE bank, R` |
| `bR (60+b)` | `bR a2 bank` | `PUSH bank, R` |
| `bR (70+b)` | `bR a3 bank` | `POP R, bank` |
| `bR (80+b)` | `bR a4 bank` | `POPFRONT R, bank` |
| `bR (90+b)` | `bR a5 bank` | `COUNT R, bank` |
| — | `bR a6 bank age` | `BWRITE bank, age, R` |

Hexadecimal `R` is a named register number 0–14. Short forms encode a
bank number 0–15 in the operation byte. Extended forms take one
unsigned bank-ID byte. In both forms the selected bank must exist at
execution. Each explicit read, replacement, append or pop charges `U(actual value
length)` in addition to dispatch. COUNT charges dispatch only. All
width, fullness and age checks apply before exposing a result.

| Explicit age byte (hex) | Zero-based age |
| --- | --- |
| `00–3f` | The immediate byte |
| `40–7f` | `(byte − 40h) + i` |
| `80–bf` | `(byte − 80h) − i` |
| `c0–ce` | Unsigned eight-byte word in register `byte − c0h` |
| `d0–ef` | `(byte − d0h) + 2i` |
| `ff` followed by ULEB128 | The following canonical uint32 |

Here `i` is the innermost active loop ordinal. An indexed form outside
a loop fails. An unlisted age byte or an age outside `[0, count)`
fails on execution. The scanner consumes the extended age integer as
part of the instruction, even in skipped code.

In scalar source positions, selectors `40–7f` encode a bank and mode.
Let `bank = (selector − 40h) div 8` and `mode = selector mod 8`.
Modes 0–5 read the corresponding constant age. Mode 6 reads age `i`.
Mode 7 reads age `count − 1 − i`, so ordinal zero selects the oldest
**live** value even in a partially filled bank. These sources charge
`U(actual length)` on every read. Numeric positions require an
eight-byte bank value. A source field that encodes only six selector
bits, such as SLICE, can use BREAD into a register first.

Destination nibble `f` is the short encoding of `push(b0)`. A vector
selector from `80` through `bf` encodes `pop(b0):1` through
`pop(b0):64`. These forms require a declared bank 0. To store an
instruction result in another bank, select a register destination and
use `PUSH`, `WRITE` or `BWRITE` with the chosen bank ID. All source
values are consumed before assigning the result, including when the
vector and result use the same bank. Bank 1 has no special operations.

#### Shared code

Scan all declared bodies before scanning main. Every body must be
structurally valid. A body containing a SUCCESS marker, SIGSITE, CALL or BATCH
fails the input, including in an unselected branch. Record its maximum
REPEAT depth and IF depth. In main, `b0 3f id` calls the body named by its
ID. The ID is a canonical uint32 ULEB128 and must name a definition when
scanned. A call costs one dispatch. At invocation require that the
caller's active depths plus the callee's respective maximum depths fit
four REPEATs and 32 IFs. The callee inherits the active ordinal. It
shares registers, banks, stream, signature site, curve and work balance.
On reaching the end of the body, resume main immediately after CALL with
the caller's loop context restored. The program supplies arguments and
results through the shared registers and banks. No per-call local arena
or result tape is allocated.

The unified scanner recognizes the bank instructions, their extended
operands, CALL and BATCH before applying the ordinary SUCCESS table. A bank
operation with register nibble `f`, or a CALL or BATCH with a nonzero
nibble, is a structural error. A SUCCESS encountered in main succeeds the authenticated
input during its scan. For SIGSITE HERE/SAVE, number main starting at zero,
expanding its loops as usual. Each CALL or BATCH occupies one instruction index.
The directory and definitions contribute no indices. The rescan costs
`U(main byte length)`.

For example, this complete program declares one two-slot bank of
one-byte values. Its only routine overwrites the oldest value with r0.
Main calls it three times and pops the oldest surviving value into r1.

```text
01 01 02  01 02  b0 50             # one bank, one two-byte body
b0 15 11  b0 3f 00                # r0 = 01, call
b0 15 12  b0 3f 00                # r0 = 02, call
b0 15 13  b0 3f 00                # r0 = 03, call
b1 80  c1 ff 01 02                # pop front, verify r1 == 02
```

#### Batched calls

`BATCH` encodes a sequence of calls that supply arguments to the first
registers of each routine. It is permitted only in main and can appear
inside an IF or REPEAT. Integers marked `uint` use shortest-form uint32
ULEB128. A byte is an unsigned octet.

```text
b0 3e
last_ordinal:byte  payload_length:uint
arity:byte × routine_count
cursor_count:uint  bank_id:byte × cursor_count
payload[payload_length]
```

Require a nonempty payload, arities in 0–15, at most 255 cursors, and
a declared bank for every cursor. Multiple cursors can refer to the
same bank. Each cursor stores an unsigned four-byte age. For every
BATCH reached during the structural scan require
`bank_slot_bytes + 4 × cursor_count ≤ 520,000`. Cursors are private
to a batch visit and reusable across batches. The largest cursor table
in the scanned main determines the reservation.

Scan exactly to the end of the payload as a sequence of records. Each
record starts with a routine ID (`uint`) and has one operand per
declared arity for that ID. Reject an unknown routine or cursor,
an oversized literal, truncation or a noncanonical integer during the
scan, including in an unselected branch. Record bytes are operands
and cannot introduce a SUCCESS marker.

| Selector byte | Operand |
| --- | --- |
| `00` | Read a `uint` length in 0–520 and that many literal bytes. |
| `01–ff` | Select cursor `selector − 1` and read a `uint` zigzag delta. Even `n` means `n / 2`. Odd `n` means `−(n + 1) / 2`. |

BATCH executes the payload once per ordinal from zero to `last_ordinal`,
inclusive. It counts as one level of REPEAT nesting, including the
structural limit of four. At the start of every visit, set all its ages
to zero. Process the operands left to right. For a cursor operand, add the
signed delta to its previous age with exact arithmetic. Require a live
entry at the resulting age, copy its value, and retain the age for that
cursor. Assign the operands to `r0`, `r1`, … before entering the routine.
Later records see the routine's writes. Registers and banks persist
between visits. A callee inherits the batch ordinal and the usual
combined control-depth checks. On exit restore the caller's ordinal.

In addition to dispatch, BATCH costs `U(routine_count + cursor_count)`
at entry and `U(4 × cursor_count)` per visit. Debit one tick per invoked
record and `1 + U(value bytes)` per operand. Each record counts as a
dispatch for execution counters. Body instructions pay their usual
charges. For SIGSITE numbering, the batch header and all its records
together count as one main instruction.

### Instructions

[Constants and witness reads](#constants-and-witness-reads) ·
[Control flow](#control-flow) · [Registers and result destinations](#registers-and-result-destinations) ·
[Byte strings and bitwise operations](#byte-strings-and-bitwise-operations) ·
[Arithmetic and comparisons](#arithmetic-and-comparisons) ·
[Hashing and Merkle paths](#hashing-and-merkle-paths) ·
[Transaction signatures](#transaction-signatures) · [Timelocks](#timelocks)

Unless specified otherwise, `a`, `b`, `src`, `i`, `prefix`, `index`,
`state`, `condition`, `key`, `signature` and `message` are scalar
sources. The `high` and `low` operands of `JOIN_BITS`
and the `start` operand of `CHAIN` are also scalar sources. Counts,
flags, bit widths and other fixed parameters are unsigned immediate
bytes unless specified otherwise.

#### Constants and witness reads

| Encoding | Instruction and operands in wire order | Execution |
| --- | --- | --- |
| `b? 00` | `CONST length literal` | Read a CompactSize length in 0–520 and return that many following program bytes. |
| `0?` | <a id="op-read"></a>`READ n` | Read `n` stream bytes. Require `1 ≤ n ≤ 255`. |
| `b? 01` | `ARG` | Read a CompactSize length in 0–520 from the stream, followed by that many bytes, and return the bytes. |
| `b? 2a` | `LOAD32` | Consume four stream bytes as an unsigned little-endian integer and return its eight-byte word. |
| `b? 2b` | `LOADCOMPACT` | Consume one shortest-form Bitcoin CompactSize integer from the stream and return its eight-byte word. All uint64 values are allowed. |
| `b? 2c` | `PACKCOMPACT a` | Require an eight-byte value. Serialize its unsigned value in shortest-form CompactSize. |
| `b? 2d` | `UNPACK a format` | Decode bytes in the selected format and return an eight-byte word. |
| `b? 2e` | `PACK a format` | Require an eight-byte value and serialize it in the selected format. |

Format `00` is a minimal little-endian signed-magnitude Script number
in the signed int64 range. The nine-byte encoding of the minimum is
`00 00 00 00 00 00 00 80 80`. Formats `01` and `02` are unsigned
little-endian and unsigned big-endian respectively. For both, `UNPACK`
accepts zero through eight bytes including padding. `PACK` emits the
shortest representation, with an empty string for zero. Other format
bytes fail on execution. These three serialization instructions use
ordinary byte-string selectors.

#### Control flow

| Encoding | Instruction and operands in wire order | Execution |
| --- | --- | --- |
| `b0 14` | `IF condition t f true_body false_body` | Read CompactSize lengths `t` and `f`, then the two bodies occupying exactly those lengths. Execute the first for the single byte `01`, the second for the empty string. Any other condition fails. |
| `50` | `REPEAT last_ordinal length body` | Require nonzero `length` and exactly that many bytes for the body. Execute the body for each ordinal from zero through `last_ordinal`, inclusive. At most four loops may be active. On return the enclosing ordinal applies again. |
| `b0 13` | `VERIFY a` | Fail if boolean conversion returns false. |

The one-byte `last_ordinal` encodes exactly `last_ordinal + 1` visits.
`00` visits once, `01` visits twice, and `ff` visits 256 times. Exit
after the visit at `last_ordinal` without incrementing the ordinal.
The structural scan visits the body once.
[Optional wide body extension](register-script-widerepeat.md)

Both ranges of an `IF` must fit even when one will be skipped. Only the
selected body executes. Empty bodies are permitted. On completion,
execution continues immediately after both bodies. At most 32
conditionals may be active, independently of the loop limit.

`REPEAT` and `VERIFY` write no result. To branch on a byte string,
use `TRUTH` to get the canonical boolean required by `IF`.

#### Registers and result destinations

The fifteen named registers hold byte strings. `MOVE` (`b? 15`)
copies one scalar source to the encoded destination. Declare a bank
to collect multiple values. Its ID appears explicitly in assembly.
The short destination `push(b0)` and grouped vector source `pop(b0):N`
use the encodings described above.

Use `COUNT` and `BREAD` to inspect a bank, `BWRITE`
to update a live entry, and `PUSH`, `POP` or `POPFRONT` to change
its live endpoints.

#### Byte strings and bitwise operations

| Encoding | Instruction and operands in wire order | Execution |
| --- | --- | --- |
| `b? 0b` | `SIZE a` | Return the byte length as an eight-byte word. |
| `6?` | `JOIN vector` | Return the concatenated segments. Require at most 520 output bytes. |
| `3?` | `SLICE flags start length out` | Use bits 0–5 of `flags` as a scalar selector. If bit 6 is set, add the innermost loop ordinal times `length` to `start`. Bit 7 selects byte units when set and bit units otherwise. Extract the unsigned field at `start` with the given `length`, in those units, and return it in `out` big-endian bytes. Require that the range fits the source, `out ≥ 1`, and the field width fits `out`. |
| `4?` | `JOIN_BITS high low shift out` | Both sources have at most eight bytes. Return `BE((high << shift) + low,out)` using their unsigned values. Require `shift ≤ 64`, `low < 2^shift`, and `1 ≤ out ≤ 8`. |
| `9?` | `DIGITS src offset width count` | Read `count` consecutive unsigned `width`-bit fields of `src`, starting at bit `offset`. Return one byte per field, in order. Require `1 ≤ width ≤ 8`, `1 ≤ count ≤ 64`, and that the fields fit the source. |
| `b? 29` | `BYTEREV a` | Reverse the order of bytes in `a`, preserving the bit order within each byte. |
| `b? 25`, `b? 26`, `b? 27` | `XOR a b`, `AND a b`, `OR a b` | Apply the named bitwise operation to each pair of corresponding bytes as specified below. |
| `b? 28` | `INVERT a` | Return each byte of `a` XORed with `ff`, in order. |
| `b? 02` | `EQUAL a b` | Return byte-string equality. |
| `c?` | <a id="op-verify-equal"></a>`VERIFY_EQUAL rhs` | The low nibble selects the left register and must be in `0–e`. Compare with scalar source `rhs`. If `rhs = ff`, instead read a one-byte length and that many inline literal bytes. Fail on inequality. |

`XOR`, `AND` and `OR` align their inputs at byte zero.
Let `n = max(len(a), len(b))`. For each position `i` from zero to
`n − 1`, use `00` for a missing input byte. The result has exactly
`n` bytes, including any trailing zeroes. `INVERT` and `BYTEREV`
preserve the input length. All five instructions operate directly on
the raw bytes, including empty strings and values up to 520 bytes.
For example, `XOR(f0 0f 00, 33)` returns `c3 0f 00`, and
`AND(f0 0f 00, 33)` returns `30 00 00`.
[BIP 441 bitwise operations](https://github.com/bitcoin/bips/blob/master/bip-0441.mediawiki#bit-operation-opcodes) ·
[GSR extended primitives](https://github.com/jmoik/bips/blob/0254e6b5728a657575c1015b79682279bb608914/bip-unknown-extended-primitives.md)

`VERIFY_EQUAL` writes no result.

#### Arithmetic and comparisons

`ADD`, `SUB`, `MUL`, `NUMEQUAL` and `LT` have
numeric source positions. A named register in such a position must
contain exactly eight big-endian bytes. Selectors `10–1f` supply the
numbers 0–15, `20–2f` supply zero and `30` supplies the active loop
ordinal. Each of these immediate values is zero-extended to a word.
For an integer `x`, `word(x) = BE(x mod 2^64, 8)`. Byte operations and
hashes consume these eight bytes directly. `LT` interprets its words
as signed two's-complement values. `MUL` uses the unsigned bit patterns.

Boolean conversion regards the empty string, all-zero strings and
strings of zero bytes followed by `80` as false. All other strings are
true. Boolean results are the empty string or the single byte `01`.
For a numerical nonzero test use `NUMEQUAL` against zero followed by
`NOT`. For example the word for 128 ends in `80` and its byte-string
boolean conversion is false.

| Encoding | Instruction and operands in wire order | Execution |
| --- | --- | --- |
| `b? 03` | `TRUTH a` | Return the boolean conversion of `a`. |
| `b? 08`, `b? 09`, `b? 0a` | `BOOLAND a b`, `BOOLOR a b`, `NOT a` | Apply boolean conversion and return the logical result. |
| `b? 04`, `b? 05` | `ADD a b`, `SUB a b` | Return the word of the sum or difference, wrapping modulo $2^{64}$. |
| `b? 20` | `MUL high a b` | Multiply two words and write both halves as specified below. The header gives the low destination. |
| `b? 06`, `b? 07` | `NUMEQUAL a b`, `LT a b` | Return numerical equality or the result of testing `a < b`. |
| `a?` | `SUM_ABS src pivot out` | For each unsigned byte `b` of `src`, sum `abs(pivot − b)`. Return the sum as `BE(sum,out)`. Require at most 64 source bytes and `1 ≤ out ≤ 8`. |

The five bytes of `MUL` are `0xb0 | low`, `20`,
`high`, `a`, and `b`. For example, `b0 20 01 02 03` multiplies
`r2` by `r3` and writes the high half to `r1` and the low half to
`r0`. Interpret `high` as a destination byte from
`00` through `0f`. Any larger value fails on execution. Decode both
sources before writing either destination. Compute the exact unsigned
product $t=\mathrm{word}(a)\cdot\mathrm{word}(b)$. Write the word
$\lfloor t/2^{64}\rfloor$ to `high`, then the word $t\bmod 2^{64}$
to `low`. Each write follows the ordinary register or result-stack
destination rule. Naming the same register twice retains the low half.
Two stack destinations push the high half first and leave the low half
on top.

For example, multiplying the word represented by $-1$ by the word
represented by $-1$ returns high $-2$ and low $1$. Multiplying $-1$ by
$2$ returns high `00 00 00 00 00 00 00 01` and low
`ff ff ff ff ff ff ff fe`. Either half can immediately serve as an
operand of arithmetic or bit slicing.

#### Hashing and Merkle paths

| Encoding | Instruction and operands in wire order | Execution |
| --- | --- | --- |
| `1?` | <a id="op-hash"></a>`HASH n vector` | SHA256 of the segments concatenated in order, truncated to the first `n` bytes. Require `1 ≤ n ≤ 32` and at most 1,024 preimage bytes. An empty vector hashes the empty string. |
| `b? 0e` | `HASH256 a` | Return SHA256 of the 32-byte SHA256 digest of `a`. |
| `e?` | `CHAIN state start end widths vector` | Apply an addressed hash chain as defined below. |
| `7?` | `PATH prefix index mode widths node` | Fold an addressed binary Merkle path as defined below. |

##### Addressed hashing

For both instructions the byte `widths` encodes the two widths
`w = 1 + (widths >> 5)` and `n = 1 + (widths & 31)`. Let `H(x)` be
the first `n` bytes of SHA256 of `x`.

<a id="op-chain"></a>**CHAIN.** Take the initial `n`-byte state and the starting index from
their scalar sources. The start source is at most eight bytes. `end` is
an immediate unsigned byte. Require `start ≤ end ≤ 2^(8w)`. Let `P`
be the concatenation of the expanded vector and `p` its number of
segments. Require `p + 2 ≤ 64` and `len(P) + w + n ≤ 1024`, including
for a zero-round chain. For each integer `j` from `start` inclusive
to `end` exclusive set `state = H(P || BE(j,w) || state)`. Return the
final state.

<a id="op-path"></a>**PATH.** Read `prefix` and `index` as scalar sources. The index is
at most eight bytes and its unsigned value must fit `w` bytes. Let
`P` be the prefix bytes and `d = mode & 127` the depth. Read the
`n`-byte initial node from the witness stream when `node = ff`, or
from the indicated scalar source otherwise. Read `d` further
`n`-byte siblings from the stream in leaf-to-root order. Require
`len(P) + 2w + 2n ≤ 1024`, including for depth zero.

If bit 7 of `mode` is set, first replace the node with
`H(P || BE(0,w) || BE(index,w) || node)`. Then for heights `h` from
1 through `d`, place the current node on the left if the low bit of the
current index is zero, or on the right otherwise. Place the next sibling
on the other side. Shift the index right by one bit and replace the node
with `H(P || BE(h,w) || BE(index,w) || left || right)`. Return the final
node. The index may retain high bits above the folded levels. This makes
the parent address usable in an enclosing tree.

#### Transaction signatures

| Encoding | Instruction and operands in wire order | Execution |
| --- | --- | --- |
| `d?` | <a id="op-sighash"></a>`SIGHASH type` | Return the 32-byte transaction signature digest for the immediate hash type. |
| `b? 2f` | <a id="op-sighash-ancestor"></a>`SIGHASH_ANCESTOR_DEPTH_N N` | Return the 32-byte DEFAULT transaction digest scoped to the ancestor `N` edges above the executing leaf. The depth occupies one immediate byte. |
| `b0 1b` | `SIGSITE site [register]` | Set the signature site from a scalar source or the current instruction's index, as defined below. |
| `b0 23` | `LOADCURVE descriptor` | Select a registered curve by literal ID or install six explicit parameters in `C`. |
| `b? 24` | `BIP340SCHNORR key signature message` | Verify an x-only Schnorr signature on `C` over the supplied 32-byte message and return a boolean. |

The companion curve BIP specifies the descriptor encoding, registry,
signature algorithm and charges for `LOADCURVE` and `BIP340SCHNORR`.
[Curve instructions](register-curves.md#specification)

`SIGHASH type` returns the digest for the hash type encoded in the program.
Compute

```text
TaggedHash("TapSighash", 00 || SigMsg(type, 1) || tapleaf_hash || 00 || LE32(site))
```

Here each `00` is one zero byte, `LE32` encodes four little-endian
bytes, and `SigMsg` is the BIP 341 common
signature message for the spending transaction, spent outputs, current
input and optional annex. If present, the annex commitment includes its
CompactSize length. Accept types `00, 01, 02, 03, 81, 82, 83` (hex).
A SINGLE type without a corresponding output fails. The initial site is
`0xffffffff`. The most recently executed `SIGSITE` continues to apply
after its enclosing loop or branch exits. Validators may cache digests
by input, site and hash type. Charging is independent of cache hits.
[BIP 341](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki)

`SIGHASH_ANCESTOR_DEPTH_N` uses the authenticated control block. Let
`m` be its number of 32-byte siblings. When the instruction executes,
require `1 ≤ N ≤ m ≤ 128`. Depth one selects the parent and depth
`m` selects the spent output's Merkle root. A depth-zero spend fails
if it executes this instruction. The scan consumes the depth byte even
in an unselected arm.

Start with the authenticated TapLeaf hash of the decoded program. For
each of the first `N` siblings in control-block order, sort the two
32-byte hashes lexicographically and compute the BIP 341 TapBranch.

```text
k[0]   = tapleaf_hash
k[i+1] = TaggedHash("TapBranch", min(k[i], sibling[i]) || max(k[i], sibling[i]))
digest = TaggedHash("RegScript/AncestorSighash", 00 || SigMsg(00, 1) || k[N] || 00 || LE32(site))
```

The signing message commits to the ancestor hash. Leaves at different
depths that select that ancestor produce the same digest for the same
transaction, input, annex and site. Each leaf must enforce the spending
policy intended for that subtree. A signer can therefore sign once and
choose an eligible specialized leaf after deriving the signature. The
spent scriptPubKey and outpoint remain covered by the DEFAULT message.

An uncached validator may retain a view of the immutable control block
through execution and replay the first `N` branches from `k[0]` on each
call. At depth 128, this retains **4,096 bytes of siblings** (4,097
bytes including the control header). The fold needs one running hash
and SHA-256 workspace. Alternatively the validator may save
`k[1] … k[m]` during authentication, also at most 4,096 bytes, and
release the control bytes when otherwise unused. Charge the same
`25 + 3N` additional ticks either way. Digest caches must distinguish
the selected ancestor, signature site and transaction context from
ordinary `SIGHASH` entries.

Number instructions in wire order starting at zero. Replace each
`REPEAT` with `last_ordinal + 1` copies of the body, recursively.
The `REPEAT` header occupies no index. Each `IF` occupies one index,
followed by its true arm and then its false arm. Both arms occupy
indices regardless of execution. Operand bytes and literals occupy no
indices. A scan can count each loop body once and multiply by the
repetition count. To locate an instruction in a loop, add the expanded
body count times the current ordinal for each enclosing loop.
The physical program limit and four nested loops bound the expanded
instruction count below $4{,}000{,}000 \\cdot 256^4 < 2^{54}$.

The first operand of `SIGSITE` selects one of three forms.

| Operand | Assembly | Effect |
| --- | --- | --- |
| Scalar selector | `SIGSITE site` | Read up to four bytes as an unsigned big-endian integer and select that site. The empty string selects zero. Four `ff` bytes restore the initial site. |
| `ff` | `SIGSITE here` | Select this instruction's index. |
| `fe register` | `SIGSITE here register` | Select this instruction's index and write it into the named register as four big-endian bytes. The destination operand is a byte in `00–0e`. |

The `fe` and `ff` forms fail if the index is at least `0xffffffff`.
The structural scan consumes the destination byte of `fe` even in
unselected branches. The destination value is checked on execution.
The scalar form reads the content of a source. For example, a register
containing a single byte `fe` selects site 254.

The signed example below checks two signatures from the same key. The
witness stream carries 64 bytes for site 2, then 64 bytes for site 7.

```text
LOADCURVE secp256k1
CONST r0 <x-only key>
REPEAT 1
    SIGSITE here
    READ r2 64
    SIGHASH r3 DEFAULT
    BIP340SCHNORR r4 r0 r2 r3
    VERIFY r4
END
```

To reuse a site after an intervening check, `SIGSITE here r1` saves
the index as it selects it. A later `SIGSITE r1` restores the saved
site. The save-and-restore vector checks a signature at site 2,
a second at site 9, and the first signature again after restoring site 2.

To require a Schnorr transaction signature, supply this digest as the
message operand of `BIP340SCHNORR` and enforce the returned boolean
with `VERIFY`. For secp256k1, select curve ID 0. The signed 53-byte
program below commits to a 32-byte x-only key and reads a raw 64-byte
signature from the witness stream. The hash type is the immediate byte
of `SIGHASH`. Programs may reuse its digest across multiple keys.

| Program bytes (hex) | Operation |
| --- | --- |
| `00 00` | No banks or routines |
| `b0 23 00 00` | `LOADCURVE` ID 0 (secp256k1) |
| `b0 00 20 <32-byte key>` | `CONST` key into `r0` |
| `01 40` | `READ` 64 signature bytes into `r1` |
| `d2 00` | `SIGHASH DEFAULT` into `r2` |
| `b3 24 00 01 02` | `BIP340SCHNORR r0 r1 r2` into `r3` |
| `b0 13 03` | `VERIFY r3` |

A well-framed invalid signature returns false. An incorrect operand
length fails execution. A policy that allows an absent signature must
decide how to handle its empty slot before executing the check.
[Curve verification](register-curves.md#signature-verification) ·
[Signed secp256k1 example](web/wasm/policy_samples.py)

#### Timelocks

Each assigned `TIMELOCK` mode takes one scalar source, `amount`. Decode
`amount` as a minimally encoded nonnegative Script number of at most five
bytes. Let `L` be the spending transaction's `nLockTime` and `S` the
executing input's `nSequence`, both unsigned 32-bit integers.

| Encoding | Mode | Required comparison |
| --- | --- | --- |
| `b0 11` | `ABS_HEIGHT` | `amount ≤ L < 500000000` (block height) |
| `b0 12` | `REL_BLOCKS` | Bit 22 of `S` is clear and `amount ≤ (S & 0xffff)` (blocks) |
| `b0 1c` | `ABS_TIME` | `500000000 ≤ amount ≤ L` (Unix timestamp in seconds) |
| `b0 1d` | `REL_TIME512` | Bit 22 of `S` is set and `amount ≤ (S & 0xffff)` (512-second intervals) |

Both absolute modes require `S ≠ 0xffffffff`. Both relative modes require
transaction version ≥ 2, interpreted as an unsigned 32-bit integer,
and bit 31 of `S` clear. The relative amount is a count in the range
0 through 65,535. Only bits 31, 22 and 0 through 15 of `S` participate
in a relative check. These requirements also apply when the count is zero.

The host enforces transaction finality and sequence locks. For example,
a transaction with `L = 900000` satisfying `TIMELOCK ABS_HEIGHT 900000`
can first be mined at height 900,001. Absolute time locks use the median
time past of the block preceding the candidate block. Relative time
locks measure from the median time past of the block preceding the spent
output's confirmation to that of the block preceding the candidate block.
[BIP 65](https://github.com/bitcoin/bips/blob/master/bip-0065.mediawiki) · [BIP 68](https://github.com/bitcoin/bips/blob/master/bip-0068.mediawiki) ·
[BIP 113](https://github.com/bitcoin/bips/blob/master/bip-0113.mediawiki)

Operation bytes `1e` and `1f` are reserved for future timelock
rules that a soft fork may impose. When executed, `b0 1e xx` and
`b0 1f xx` each cost one dispatch
and accept any value of `xx` from `00` through `ff`. The byte must be
present within the current code body. Execution continues at the next
instruction with the registers, stacks and witness cursor unchanged.
All subsequent checks and the normal exit rules apply. Wallets should
use only assigned modes when constructing spending policies.

### Work accounting

Count each input's physical serialized witness bytes `W`, including the item
count, length prefixes, transmitted program and any annex. Use zero for an
input without a serialized witness field. In a transaction containing a
`da` input, a sibling with an empty witness serializes a one-byte zero
item count and contributes 165 CU. [BIP 144 serialization](https://bips.dev/144/#serialization)

If the transaction contains a `da` input, reserve a shared work budget
before executing any RegScript program. Add one contribution per input.
Use the amount in an authenticated, decoded `da` header when present. It
can specify 0 through 4,000,000 compute units (CU). For all other inputs,
use `164 + W` CU and apply their own execution rules. A transaction with
no participating input reserves zero. Reject the block if its total
reservations exceed **4,000,000 CU**. Apply Bitcoin’s block-weight and
signature-operation limits independently.

Initialize one transaction balance to **four ticks per reserved CU**.
Debit the shared balance in ticks, with no per-input rounding. Each
participating input pays `ceil(D/8)` once for its authenticated decoded
program of `D` bytes, including a program that reaches structural
`SUCCESS`. Debit one tick per declared bank and per routine while
reading the directory. Debit one tick per executed instruction,
including each executed `REPEAT`, `CALL` and `IF`. An unaffordable
debit fails the transaction before the priced operation. Unused ticks
expire with the transaction. The entire reservation counts against the
block limit. Future opcodes in this leaf draw on the same balance.

Use `U(x) = ceil(x/8)`, with `U(0) = 0`. For a SHA256 message of `x`
bytes use `B(x) = ceil((x + 9)/64)`. All debits below **add** to
the dispatch charge.

For every vector operand, let `q` be the number of encoded selectors
and `m` the total number of segments they contribute. Charge
`U(q) + U(m)` for that instruction. A scalar selector contributes one
segment even when its value is empty. A stack-group selector contributes
one segment per selected value. Four scalar selectors therefore cost two
ticks for traversal. An empty vector costs zero for traversal.
The following operation charges use `m` and the concatenated byte
length `L` of those segments.

| Operation | Additional ticks |
| --- | --- |
| `HASH` | `B(L) + U(m)` |
| `JOIN`, `SLICE` | `U(output bytes)` |
| `REPEAT` | `U(body bytes)` each time execution enters the loop, plus all executed body instructions |
| `DIGITS` | Number of digits |
| `SUM_ABS` | Source byte length |
| `VERIFY_EQUAL`, `EQUAL` | `U(max(len(a),len(b)))` |
| `SIGHASH` | 25 |
| `SIGHASH_ANCESTOR_DEPTH_N` | `25 + 3N`, including each selected TapBranch |
| `SIGSITE here`, `SIGSITE here register` | `U(encoded main bytes)` |
| `CONST`, `ARG`, `MOVE` | `U(value bytes)` |
| `BREAD`, `BWRITE`, `WRITE`, `PUSH`, `POP`, `POPFRONT`, and each inline bank source | `U(value bytes)` for each explicit operation or inline source |
| `COUNT`, `CALL` | Zero beyond dispatch and instructions executed by the callee |
| `LOAD32` | 1 |
| `LOADCOMPACT`, `PACKCOMPACT` | `U(CompactSize encoding bytes)` |
| `UNPACK`, `PACK` | `U(max(input bytes, output bytes))` |
| `TRUTH`, `NOT`, `VERIFY`, `BOOLAND`, `BOOLOR` | `U(sum of operand byte lengths)` |
| `XOR`, `AND`, `OR`, `INVERT`, `BYTEREV` | `U(sum of operand byte lengths)`, charged before producing the result |
| `HASH256` | `1 + B(input bytes) + 1 + B(32)` |
| `MUL` | 1 for the full product, including both writes |
| `LOADCURVE` | Zero for an ID. For an explicit descriptor of width `w`, `U(1 + 6w) + 4 × U(w)²`. |
| `BIP340SCHNORR` | 199 for ID 0, 2,999 for ID 1 or the initial selection, and `max((10w + 4) × U(w)², 199 + w × (50 + 4 × ceil(w/4)²))` for explicit parameters. |
| `READ`, `JOIN_BITS`, `SIZE`, `ADD`, `SUB`, `NUMEQUAL`, `LT`, `IF`, `TIMELOCK`, scalar `SIGSITE` | Zero |

A bank-0 result destination and a stack-group selector pay the containing
instruction's charges.

For **CHAIN**, let `p` be the number of expanded prefix segments, `P`
their total byte length, `w` the counter width, `n` the digest width and
`r = end − start`. After operand validation debit the following once in
addition to the vector, source and dispatch charges.

```text
1 + U(p + 2) + r × B(P + w + n) + U(max(r − 1, 0) × p)
```

This charges the padded full preimage on each round and groups repeated
segment visits once per invocation. The zero-round case pays setup.
An implementation may prepare the SHA-256 prefix once and copy its
state on each round.

For **PATH**, `P` is the byte length of the single prefix operand,
`d` is the depth, and `f` is one if the initial leaf is hashed or zero
otherwise. In addition to source and dispatch charges, debit

```text
1 + U(2 + d) + (d + f) × (B(P + 2×w + 2×n) + 1)
```

Use the parent message price for the optional initial leaf. This
overestimates its compression count by at most one block. Actual
digest inputs, child order and the hash-block diagnostic counter use
the real preimages. Debit the entire loop before the first hash.
[Tariff derivation and corpus comparison](studies/chain-path/pricing.md)

## Rationale

### Why these work prices

The 164 CU default base corresponds to the 41 stripped bytes of a
transaction input. With only default contributions the total reservations
fit under physical block weight. A smaller physical encoding reduces its
default contribution. An explicit header lets a protocol reserve the
compute its verifier requires independently of the transport choice.
The 4,000,000 CU cap limits admitted execution to 16,000,000 ticks per
block. Transaction-hash construction, decoding and ordinary Bitcoin
validation have their own costs. [Measurements and limits](studies/normalized-ops/executed-work.md)

The named Schnorr prices include dispatch and cost 200 ticks for
secp256k1 and 3,000 for P-521. Those prices limit a block to 80,000 or
5,333 checks, respectively, before shared costs. The explicit-curve price
also accounts for scalar width and the number of 32-bit limbs in a
modular product.
[Calibration and replay](studies/pricing/README.md)

In the Apple M4 calibration, repeated named Schnorr checks used about
15.8 million work units per workload. Median native VM times across the
calibration and publication replay were 1.22–1.25 s for secp256k1 and
1.22–1.23 s for P-521. The benchmark uses preauthenticated leaves
and a preallocated workspace. Mixed operations, late rejection, and full
validation across CPUs still need measurement. In that flat-leaf study,
the signed secp256k1 example weighs 530 WU without an annex. Its default P-521 example uses a
343-byte annex, including the tag, at 974 WU to fund its 3,039 units.
[Block workloads and signed spends](studies/pricing/README.md#block-scale-measurements)

### Instruction and witness layout

Byte-sized register selectors and counted code bodies keep repeated
cryptographic operations compact. `CHAIN` and `PATH` expose the
address fields and digest widths to the program, so their definitions
can serve multiple signature and commitment schemes. Distinct fixed-size
and length-prefixed reads let standard signatures keep their wire layout
and ordinary policies distinguish an empty signature from a present one.
A historical research extension used selectors `40–4e` to read one byte
of a register at the loop ordinal. Leaf `da` assigns that range to bank operands.

The stream preserves the wire layout of a signature. Fixed-width fields
need no internal length prefixes. The per-instruction charges and the
transaction compute balance bound execution even for nested loops.

Wrapping addition and subtraction let a program perform arithmetic on
machine words using the existing numeric instructions. A program that
requires an exact signed sum must bound its operands or check for signed
overflow. The full product lets a program propagate carries when
multiplying multiword field elements. The standard 197-byte SLH-DSA
program instead uses bit fields, hash chains and Merkle paths. The
arithmetic study measures the two uses separately.
[Arithmetic measurements](studies/arithmetic/README.md)

On the published 197-byte SLH-DSA spend, the native verifier took
88 µs with both addressed instructions. On the same SHA-256 transcript,
the fastest tested current-ISA replacement for CHAIN alone took 176 µs.
The fastest replacement for PATH alone took 114 µs. Removing both added as
little as 65 serialized witness bytes, while the fastest replacement
with experimental SHA-256 midstate support took 191 µs. Finney spends
a smaller fraction of its runtime folding Merkle paths.
[Declared-deque comparison and benchmarks](studies/chain-path/README.md)

The reserved `SUCCESS` encodings let future soft forks assign
instructions independently. Scanning instruction boundaries preserves every
byte value in literal data. Wallets should omit `SUCCESS` instructions from
every branch of a tree they fund until the rules they rely on activate.
[BIP 342 upgrade mechanism](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#specification)

Encoding the mode in the operation number commits each timelock to its
clock and unit even when the amount comes from the witness. Wallets must
still account for the single `nLockTime` per transaction and `nSequence`
per input when combining spending conditions.
[Miniscript timelock type mixing](https://github.com/bitcoin/bips/blob/master/bip-0379.md#timelock-type-mixing)

## Backward Compatibility and Deployment

This proposal gives an unassigned P2MR leaf version additional validation
rules. P2MR validators that implement BIP 360 alone accept authenticated
future leaf versions. Enforcing the new rules requires a soft fork.
The example version and tariff are proposed parameters. Activation and a
final assignment require separate coordination. The curve instructions, the
pooled compute reservations and 64-bit numeric rules are part of the
initial leaf definition. Increasing the allowance after activation could
admit spends that failed the active work limit.

### Program transport

The external BIP 360 proposal permits either a raw program or selector byte
`0x04` followed by a 4HALF stream. 4HALF Compression is the proposal’s
name for Julian Moik’s 4H format. P2MR tries to authenticate the raw
item first. On a commitment miss it decodes the tagged item and
authenticates the result before leaf dispatch. RegScript reads bank
capacities and prices entry from the authenticated decoded program.
The default compute contribution uses the physically transmitted witness.
[P2MR program compression](p2mr-program-compression.md) · [Stwo measurements](studies/declared-deque-results.md)

## Verification

For the `0xda` instruction set preceding `SIGHASH_ANCESTOR_DEPTH_N`,
Lean checks models of two C entry points against the executable
specification. `rs_verify` verifies a standalone input,
and `rs_verify_pooled` uses a transaction’s shared work budget. The
models agree on whether the spend passes and on all reported work counts.
The proof follows the verifier as it checks the directory, scans both
branches of conditionals, bounds routine depth, tracks `BATCH` cursors,
repeats loop bodies, and counts positions for `SIGSITE`. On pooled
success, the difference between the starting and returned tick balance
equals the work reported. [Verifier theorems](lean/RegScript/CSourceReleaseVerifier.lean) ·
[Receipt accounting](lean/RegScript/CSourceReleaseAccounting.lean)

The optimized native 4HALF decoder and the independent bit reader
agree on rejection and decoded bytes for every input and physical witness
size. The host tries the raw commitment first and carries the original
item length into pooled verification. The source models assume backed,
disjoint ABI objects, a resident workspace with available storage and
matching host services. [Native decoder](lean/RegScript/FourHNativeDecode.lean) ·
[Current proof scope and build](lean/README.md#coverage-of-the-current-release)

Revision `e93dc658` also has a wallet-level proof for its historical
HASH160 key-hash template. For every 20-byte key hash, acceptance
requires a matching public key and a signature over the authenticated
input digest. Bitcoin's surrounding validation supplies spent
outputs and checks transaction and block validity.
[Opcode coverage](interpreter/proofs/README.md#historical-opcode-coverage) ·
[Wallet safety theorems](lean/README.md#what-the-theorems-establish)

## Reference Implementation and Test Vectors

The reference interpreter authenticates and scans the leaf, executes
programs with no success marker, and reports the charged work. Its
transaction context receives the spent outputs and transaction
aggregates from the caller.
[Physical witness and transaction entry](demo/register_validation.py) ·
[Python interpreter](demo/register_vm.py) · [C11 interpreter and memory bound](interpreter/README.md) ·
[Indexed hashing](demo/indexed_hash.py) ·
[Policy values](demo/register_policy.py) · [Transaction checks](demo/register_auth.py)

These scan vectors assume an authenticated `da` leaf with one empty stream
item. Each row gives **main only**. Prefix it with `00 00` for the complete program.

| Program bytes (hex) | Result |
| --- | --- |
| `b0 14 11 03 01 b0 13 20 f0` | Succeed. The false arm contains `SUCCESS`. The true arm's failing `VERIFY` never executes. |
| `b0 00 01 f0 b0 13 20` | Fail during execution. The `f0` is a one-byte literal, and `VERIFY` receives the empty string. |
| `b0 00 02 f0` | Fail during the scan. The two-byte literal is truncated. |
| `f0 b0 00 02` | Succeed at the first byte. |
| `b0 0f 20 f0` | Succeed at `b0 0f`. The scan stops before `20 f0`. |
| `b0 00 02 b0 0f` | Succeed after execution. The two literal bytes are data. |
| `bf 10` | Succeed upon reading the reserved operation byte. |
| `bf 21` | Succeed upon reading the reserved operation byte. |
| `bf 20` | Fail during the scan. The multiplication operands are missing. |
| `bf 23` | Succeed at the effect-only header with a nonzero destination. |
| `b0 23 00 02` | Succeed at the unassigned curve ID 2. |
| `b0 23 00 fd 02 00 f0` | Fail during the scan. The ID has a nonminimal CompactSize encoding. |
| `bf 25 10` | Fail during the scan. The second `XOR` source is missing. |
| `b0 25 11 13 c0 ff 01 02` | Succeed after execution. The XOR of the one-byte constants `01` and `03` is `02`. |
| `bf` | Fail during the scan. The family `b` operation byte is missing. |
| `5f` | Succeed at the one-byte marker. The assigned `REPEAT` header is `50`. |
| `b1 13` | Succeed at the two-byte marker. The assigned `VERIFY` encoding uses destination zero. |
| `b0 1e 80 b0 13 20` | Fail during execution. The reserved timelock consumes `80` as its operand and the subsequent `VERIFY` fails. |

From the repository root, replay the 197-byte verifier with
`python3 demo/register_stream.py --bip`. Its unpadded signed example
uses an 8,220-byte witness. Its 871 instructions plus entry spend 8,731 ticks
and leave 24,805 ticks under its default reservation.
[Signed vector](demo/vectors/fips205_deque_spend.json) ·
[Authenticated bank and routine cases](demo/test_register_deque.py)

### Signed spending policy examples

These depth-one spends combine [timelocks](#timelocks), branching and
Schnorr signatures with the standard SLH-DSA-SHA2-128s verifier or a
26-chain, radix-32 one-time Winternitz (WOTS) verifier with digit sum 543. Each witness
includes the stream, program and control block and funds execution
without an annex. [SLH-DSA verifier](slh-dsa-sha2-128s-script.md) ·
[One-time Winternitz verifier](one-time-wots.md)

| Spending condition | Program bytes | Serialized witness bytes |
| --- | ---: | ---: |
| Standard SLH-DSA-SHA2-128s | 197 | 8,220 |
| `TIMELOCK ABS_HEIGHT 1` and SLH-DSA-SHA2-128s | 200 | 8,223 |
| `TIMELOCK ABS_TIME 1700000000` and SLH-DSA-SHA2-128s | 207 | 8,230 |
| `TIMELOCK ABS_HEIGHT 1`, WOTS and exactly two of three Schnorr cosignatures | 246 | 864 |
| WOTS, or Schnorr recovery with `TIMELOCK REL_BLOCKS 2` and a SHA-256 hashlock | 193 | 682 (WOTS), 359 (recovery) |
| WOTS, or Schnorr recovery with `TIMELOCK REL_TIME512 2` and a SHA-256 hashlock | 193 | 682 (WOTS), 359 (recovery) |

Starting main with `b0 11 11` adds `TIMELOCK ABS_HEIGHT 1`.
The first `11` selects the absolute height mode and the second selects
the one-byte constant with value 1. The extra dispatch raises the
upper bound for a valid signature to 13,240 ticks. The 8,223-byte witness funds
33,548 ticks.

The absolute-time example starts main with
`b0 00 04 00 f1 53 65 b0 1c 00`. The first seven bytes load the
timestamp 1,700,000,000 into `r0` as a Script number. The final three
bytes execute `TIMELOCK ABS_TIME r0`. The signed example accepts
`nLockTime = 1700000000` and rejects `nLockTime = 1699999999`.

The cosigner example selects secp256k1 and computes `SIGHASH DEFAULT`
once for all three keys. It reads one length-prefixed signature slot per
key in program order with `ARG`. An empty slot consists of a single
`00` length byte and contributes zero. For each occupied slot the
program requires `BIP340SCHNORR` to return true before counting the
signature. Exactly two valid signatures satisfy the cosigner condition.
A third signature fails the count if valid and fails verification if
invalid. The WOTS and SLH-DSA verifiers enforce root equality with
`VERIFY_EQUAL`.

In both recovery examples the WOTS branch can spend immediately. On
the Schnorr branch, `b0 12 12` requires two
blocks, with `nSequence = 0x00000002` in the signed spend. `b0 1d 12`
requires two 512-second intervals (1,024 seconds), with
`nSequence = 0x00400002`. Each recovery branch also checks the SHA-256
digest of a 32-byte preimage and the first 20 bytes of SHA-256 of the
supplied x-only key.
It reads the 64-byte signature directly and enforces `BIP340SCHNORR`
on secp256k1 over the `SIGHASH DEFAULT` digest.
[Signed policy tests](demo/test_register_policy.py)

A minimum threshold tests whether the verified signature count falls
below its target with `LT` and negates the result with `NOT`.
A range `lo ≤ x < hi` combines `NOT(x < lo)` and `x < hi` with
`BOOLAND`. Intermediate results can be reused from named registers,
indexed with `BREAD` and `BWRITE`, or saved and restored with a
named `PUSH` and `POP`. Descriptor translation, witness
synthesis and Miniscript type and satisfaction analysis remain
compiler work. [Miniscript policy fragments](https://github.com/bitcoin/bips/blob/master/bip-0379.md#translation-table)

Run the signed spends from the repository root with
`python3 -m unittest discover -s demo -p test_register_policy.py`.


## Historical profiles

The reference implementations replay two earlier experiments. Their
control headers are `e9` for the flat `e8` leaf and `f7` for the
result-tape `f6` leaf. Both have fifteen registers and two initially
empty stacks sharing a 1,000-value limit. They require both stacks
empty and the stream exhausted at ordinary exit. They have no bank
directory or inline bank operands. In the ordinary bytecode for these
profiles the entire family-`b` operation range `2f–ff` is reserved for
SUCCESS. The flat leaf starts at its first instruction. Its empty
depth-zero witness is `03 00 00 01 e9` and leaves 676 work units.

### Routine programs

The authenticated `f6` program begins with a definition table. Its
schedule occupies all bytes after the table. Every integer in this
outer encoding uses shortest-form unsigned LEB128 in the uint32 range,
except the two one-byte counts in each definition. Ordinary instruction
bodies retain their own wire encoding.

1. Read the number of definitions in 1–255. For each, read an argument
   count `A`, a result count `R`, a nonzero byte length and exactly that
   many body bytes. Require `A + R ≤ 15`. Structurally scan each body,
   including unused definitions and both arms of every `IF`. Any
   `SUCCESS` marker or `SIGSITE` instruction fails the leaf. Record the
   greatest number of simultaneously enclosing `REPEAT` instructions
   in each definition. The ordinary nesting limits apply.
2. Begin with an empty ordered list of saved results. A schedule token
   `2 + i` calls zero-based definition `i`, which must exist. Read one
   argument selector per argument. Selector zero introduces a length
   in 0–520 and that many literal bytes. For selector `u > 0`, decode
   `u − 1` using zigzag (`0, 1, 2, 3, …` mean `0, −1, +1, −2, …`).
   Add the signed delta to the previous distance for this definition and
   argument position. Require the new distance in 1 through the current
   result count, with 1 naming the newest result. Save that distance.
   Literal arguments leave their distance unchanged.
3. At each call require the enclosing schedule loop depth plus the
   definition's maximum repeat depth to be at most four. Copy the
   arguments into `r0` through `r(A−1)`, execute the body, then append
   copies of `rA` through `r(A+R−1)` in order. All registers, the
   ordinary stacks, the stream cursor, curve selection and work balance
   persist across calls. Only the schedule can call routines. Bodies
   cannot call other bodies, and return addresses take no VM storage.
4. Token `0` followed by a count in 1–256 repeats the entire remaining
   nonempty schedule that many times. At most one such token may occur.
   Each visit starts with the saved results that existed at loop entry.
   Reset every distance to zero at program entry and at the beginning
   of each visit. Ordinary VM state persists between visits. The
   schedule loop exposes its zero-based ordinal to the body. An inner
   `REPEAT` exposes its own ordinal and restores the enclosing one on
   exit.
5. Token `1` is valid only inside the schedule loop. Read one direct
   backward distance per visit. Validate every distance against the
   current list, then append a copy of the value indexed by the current
   visit's distance. A malformed token, argument or selection fails
   the entire input. The ordinary final stack and stream checks apply.

For physical input witness size `W`, the sum of saved payload lengths
plus **four bytes per saved result** must never exceed
`min(4,000,000, 16 × W)`. Rewinding at the start of a visit discards
that visit's local results. A routine body's length is bounded by its
enclosing authenticated program and the physical witness limit. Each
ordinary short `REPEAT` inside it retains its one-byte body length.

For the historical result-tape program, debit one unit per definition and per executed
schedule token. Each bound argument and each appended result costs
`U(value bytes)`. A selection additionally costs one unit per candidate.
Each reset of all distance predictors costs `U(4 × sum of argument
counts)`. Body instructions pay their ordinary charges. These rates
and the result storage bound are draft parameters.
