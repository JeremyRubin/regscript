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

This proposal defines a Pay-to-Merkle-Root (P2MR) leaf that executes a
bytecode program with fifteen registers, bounded loops, forward witness
reads and a per-input work budget. It can express hash-based signature
verification and ordinary spending conditions in the same program. The
draft assigns provisional leaf versions `0xe8` to a flat program and
`0xf6` to a program with a table of shared routines.

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

Verifying a hash-based signature requires many applications of the same
small operation. A counted loop lets the output commit to that operation
once. Registers can hold the public seed, current address and intermediate
roots while the verifier consumes the signature in wire order. A standard
SLH-DSA-SHA2-128s verifier occupies 199 program bytes. Ordinary
transaction signatures, timelocks and hashlocks can share the same
execution path. [Signed application](slh-dsa-sha2-128s-script.md) ·
[Signed spending policy examples](#signed-spending-policy-examples)

## Specification

### Entry and exit

This draft assumes the depth-zero execution rule proposed in BIP 360 PR
2388. At every path depth, authenticate the selected leaf against the
spent output and apply its leaf-version rules. At depth zero the Merkle
root is the TapLeaf hash itself. [Proposed BIP 360 change](https://github.com/bitcoin/bips/pull/2388)

For a register leaf the witness elements, in order, are one **witness
stream**, the **program**, the **control block**, and an optional **annex**.
The control block has a one-byte header followed by 0 through 128 sibling
hashes of 32 bytes each. The header is the leaf version OR 1. A
depth-zero control block is exactly `e9` or `f7`, respectively. The TapLeaf hash
commits to the leaf version, the CompactSize length of the program and
the exact program bytes.

After annex removal, the witness must contain exactly three elements.
An empty stream is serialized with a zero length byte. A cursor starts
at byte zero and advances on each read. Reading past the end fails.
The 520-byte value limit applies to values read into the VM. The stream
itself is bounded by the physical serialized input witness limit of
4,000,000 bytes, including the item count and all element length prefixes.

After authenticating the commitment and checking witness framing, scan
a flat program as described below. If its scan finds
`SUCCESS`, this input's Register Script validation succeeds immediately.
Otherwise, execute the flat program from byte zero. For a routine leaf,
read its definitions and execute its schedule as specified below.

Each input starts with empty byte strings in registers `r0` through
`r14`, empty result and alternate stacks, and signature site `0xffffffff`.
Its curve register `C` initially selects registered P-521 (ID 1).
The two stacks together may hold at most 1,000 values. A value is at
most 520 bytes. A result is assigned after its operands have been read
and any stack operands removed. A push exceeding the combined limit
fails. Each branch and loop body shares the registers, stacks, stream
cursor, signature site, curve register and budget of the enclosing program.

During execution, a failed check, stack underflow, invalid operand or
unaffordable work charge fails the input. At normal exit
the stream must be exhausted and both stacks empty. Named registers
may retain any value. An empty flat program with an empty stream succeeds
after commitment authentication. At depth zero this witness serializes as
`03 00 00 01 e9`, spends zero work units and leaves 676. A depth-zero leaf
committing to `00 01` (`READ r0 1`) fails on an empty stream.
A program that requires a computed
authorization predicate must enforce it, for example with `VERIFY`.

### Encoding and operands

The high nibble of the first byte selects an instruction family. The low
nibble names a destination, except where specified otherwise. Destinations
`0` through `e` select the corresponding register and `f` pushes a result.
In the instruction tables, `?` denotes the low nibble of the first
byte and the other digits are hexadecimal. When a row lists several
encodings, they correspond to the instructions in the order shown.
Family `b` uses a second byte to select an operation. In that family,
instructions with a fixed header use low nibble zero. Their encodings
with a nonzero low nibble are `SUCCESS` markers. Instructions that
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

An ordinal requires an active loop. Selector `10` returns the single
byte `00` and selector `20` returns the empty string. Unlisted scalar
selectors fail. Numeric positions interpret these selectors as described
in [Arithmetic and comparisons](#arithmetic-and-comparisons). The 199-byte SLH-DSA profile uses an explicit `SLICE`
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

Starting at the first byte of the program, read instructions in wire
order. The following encodings at an instruction boundary are reserved
as `SUCCESS`. All ranges are inclusive and hexadecimal.

| First byte | Second byte | Reserved symbols |
| --- | --- | --- |
| `20–2f`, `80–8f`, or `f0–ff` | None required | 48 headers in unused primary families |
| `51–5f` or `cf` | None required | 16 unused headers in the `REPEAT` and `VERIFY_EQUAL` families |
| `b0–bf` | `10`, `21–22`, or `2f–ff` | 212 operation bytes, each with all 16 destination encodings |
| `b1–bf` | `11–14`, `19`, `1b–1f`, or `23` | 165 unused destination encodings of operations that require zero |

On reading a complete marker, stop scanning immediately. The remaining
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

### Instructions

[Constants and witness reads](#constants-and-witness-reads) ·
[Control flow](#control-flow) · [Registers and stacks](#registers-and-stacks) ·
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
| `0?` | `READ n` | Read `n` stream bytes. Require `1 ≤ n ≤ 255`. |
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

#### Registers and stacks

| Encoding | Instruction and operands in wire order | Execution |
| --- | --- | --- |
| `b? 15` | `MOVE a` | Return a copy of the value. |
| `b? 16` | `DEPTH` | Return the number of result-stack entries as an eight-byte word. |
| `b? 17`, `b? 18` | `PEEK i`, `TAKE i` | Return the result-stack value at numerical depth `i`, with zero at the top. Require `0 ≤ i < DEPTH`. `TAKE` removes the entry. |
| `b0 19` | `TOALT a` | Push the value on the alternate stack. |
| `b? 1a` | `FROMALT` | Remove and return the top value of the alternate stack. |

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
| `c?` | `VERIFY_EQUAL rhs` | The low nibble selects the left register and must be in `0–e`. Compare with scalar source `rhs`. If `rhs = ff`, instead read a one-byte length and that many inline literal bytes. Fail on inequality. |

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

`ADD`, `SUB`, `MUL`, `NUMEQUAL`, `LT`, `PEEK` and `TAKE` have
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
| `1?` | `HASH n vector` | SHA256 of the segments concatenated in order, truncated to the first `n` bytes. Require `1 ≤ n ≤ 32` and at most 1,024 preimage bytes. An empty vector hashes the empty string. |
| `b? 0c`, `b? 0d` | `RIPEMD160 a`, `SHA1 a` | Return the named hash of the operand. |
| `b? 0e`, `b? 0f` | `HASH256 a`, `HASH160 a` | Return SHA256 or RIPEMD160, respectively, of SHA256 of the operand. |
| `e?` | `CHAIN state start end widths vector` | Apply an addressed hash chain as defined below. |
| `7?` | `PATH prefix index mode widths node` | Fold an addressed binary Merkle path as defined below. |

##### Addressed hashing

For both instructions the byte `widths` encodes the two widths
`w = 1 + (widths >> 5)` and `n = 1 + (widths & 31)`. Let `H(x)` be
the first `n` bytes of SHA256 of `x`.

**CHAIN.** Take the initial `n`-byte state and the starting index from
their scalar sources. The start source is at most eight bytes. `end` is
an immediate unsigned byte. Require `start ≤ end ≤ 2^(8w)`. Let `P`
be the concatenation of the expanded vector and `p` its number of
segments. Require `p + 2 ≤ 64` and `len(P) + w + n ≤ 1024`, including
for a zero-round chain. For each integer `j` from `start` inclusive
to `end` exclusive set `state = H(P || BE(j,w) || state)`. Return the
final state.

**PATH.** Read `prefix` and `index` as scalar sources. The index is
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
| `d?` | `SIGHASH type` | Return the 32-byte transaction signature digest for the immediate hash type. |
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
with `VERIFY`. For secp256k1, select curve ID 0. The signed 51-byte
program below commits to a 32-byte x-only key and reads a raw 64-byte
signature from the witness stream. The hash type is the immediate byte
of `SIGHASH`. Programs may reuse its digest across multiple keys.

| Program bytes (hex) | Operation |
| --- | --- |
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
[Signed secp256k1 vector](demo/curves/named_receipts.json)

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

Let `W` be the physical serialized byte length of this input witness, as
defined above. Count the witness item count and each item's length
prefix and bytes, including an annex when present. Initialize the work
balance to `656 + 4W`. Debit one unit for each executed instruction,
including `REPEAT` and `IF` on every visit. A debit that would make the
balance negative fails the input. The structural scan incurs no work
debit. Its single pass is bounded by the physical program size. Skipped
code incurs no instruction charges.

Use `U(x) = ceil(x/8)`, with `U(0) = 0`. For a SHA256 message of `x`
bytes use `B(x) = ceil((x + 9)/64)`. SHA1 and RIPEMD160 have the same
block count. All debits below **add** to the dispatch charge.

For every vector operand, let `q` be the number of encoded selectors
and `m` the total number of segments they contribute. Charge
`U(q) + U(m)` for that instruction. A scalar selector contributes one
segment even when its value is empty. A stack-group selector contributes
one segment per selected value. Four scalar selectors therefore cost two
units for traversal. An empty vector costs zero for traversal.
The following operation charges use `m` and the concatenated byte
length `L` of those segments.

| Operation | Additional units |
| --- | --- |
| `HASH` | `B(L) + U(m)` |
| `JOIN`, `SLICE` | `U(output bytes)` |
| `REPEAT` | `U(body bytes)` each time execution enters the loop, plus all executed body instructions |
| `DIGITS` | Number of digits |
| `SUM_ABS` | Source byte length |
| `VERIFY_EQUAL`, `EQUAL` | `U(max(len(a),len(b)))` |
| `SIGHASH` | 25 |
| `SIGSITE here`, `SIGSITE here register` | `U(encoded program bytes)` |
| `CONST`, `ARG`, `MOVE`, `PEEK`, `TOALT`, `FROMALT` | `U(value bytes)` |
| `TAKE` | `U(value bytes) + i` |
| `LOAD32` | 1 |
| `LOADCOMPACT`, `PACKCOMPACT` | `U(CompactSize encoding bytes)` |
| `UNPACK`, `PACK` | `U(max(input bytes, output bytes))` |
| `TRUTH`, `NOT`, `VERIFY`, `BOOLAND`, `BOOLOR` | `U(sum of operand byte lengths)` |
| `XOR`, `AND`, `OR`, `INVERT`, `BYTEREV` | `U(sum of operand byte lengths)`, charged before producing the result |
| `RIPEMD160` | `1 + B(input bytes) + ceil(B(input bytes)/4)` |
| `SHA1` | `1 + B(input bytes)` |
| `HASH256` | `1 + B(input bytes) + 1 + B(32)` |
| `HASH160` | `1 + B(input bytes) + 1 + B(32) + 1` |
| `MUL` | 1 for the full product, including both writes |
| `LOADCURVE` | Zero for an ID. For an explicit descriptor of width `w`, `U(1 + 6w) + 4 × U(w)²`. |
| `BIP340SCHNORR` | 199 for ID 0, 2,999 for ID 1 or the initial selection, and `max((10w + 4) × U(w)², 199 + w × (50 + 4 × ceil(w/4)²))` for explicit parameters. |
| `READ`, `JOIN_BITS`, `SIZE`, `ADD`, `SUB`, `NUMEQUAL`, `LT`, `IF`, `DEPTH`, `TIMELOCK`, scalar `SIGSITE` | Zero |

For a routine program, debit one unit per definition and per executed
schedule token. Each bound argument and each appended result costs
`U(value bytes)`. A selection additionally costs one unit per candidate.
Each reset of all distance predictors costs `U(4 × sum of argument
counts)`. Body instructions pay their ordinary charges. These rates
and the result storage bound are draft parameters.

For **CHAIN**, charge the following in addition to its vector and
dispatch charges. Let `p` be the number of expanded prefix segments,
`P` their concatenation, `r = end − start`, and
`s = floor(len(P) / 64)`. Let `t = len(P) mod 64` be the number of
prefix bytes left after those complete blocks.

```text
setup = 1 + U(p + 2)
if r = 0:  setup
if r > 0:  setup + s + r * B(t + w + n)
```

Charge setup once per invocation, including for a zero-round chain.
A nonempty chain pays once for the complete prefix blocks, which may
span vector segments. Each round pays for the one or two compression
blocks needed for the buffered tail, counter, previous digest and
SHA-256 padding. This price includes restoring the prepared hash state,
writing the counter and feeding the digest into the next round.

For **PATH**, the prefix is one scalar source, including when empty. Let
`d` be the number of siblings and `f` equal one when hashing the initial
leaf, zero otherwise. Charge the following in addition to dispatch.

```text
1 + U(2 + d)
  + d * (B(len(P) + 2*w + 2*n) + U(5))
  + f * (B(len(P) + 2*w + n) + U(4))
```

Reserve the entire hash charge before hashing any prefix or starting
any round. A validator can process `P` once and copy the SHA-256
state, including its buffered tail and message length, at each
`CHAIN` round. The consensus charge depends only on the operands.
[Aggregate work bounds and native benchmarking](validation-dos-audit.md)

## Rationale

### Why these work prices

Each executing input contributes at least 41 non-witness bytes for its
outpoint, empty scriptSig length and sequence. Those bytes weigh 164 WU.
The starting balance is four work units per WU of that input's minimum
weight, or `4 × (164 + W)`. The balances of any subset of executing inputs
therefore sum to at most **16,000,000 work units** in a 4,000,000 WU block.
Other block contents reduce the available weight. Annex bytes fund work at
the same rate as other witness bytes and pay their full weight.
[Block accounting](validation-dos-audit.md#where-the-register-bound-comes-from)

The named Schnorr prices include dispatch and cost 200 units for
secp256k1 and 3,000 for P-521. Those prices limit a block to 80,000 or
5,333 checks, respectively, before shared costs. The explicit-curve price
also accounts for scalar width and the number of 32-bit limbs in a
modular product. RIPEMD-160 pays an extra unit per four padded blocks,
rounded up. HASH160 incurs one such unit for its single RIPEMD-160 block.
SHA-256 and explicit curve load charges retain their earlier schedules.
[Calibration and replay](studies/pricing/README.md)

In the Apple M4 calibration, repeated named Schnorr checks and
RIPEMD-160 on 520-byte values each used about 15.8 million work units.
Median native VM times across the calibration and publication replay
were 1.22–1.25 s for secp256k1, 1.22–1.23 s for P-521, and 1.17–1.18 s
for RIPEMD-160. The benchmark uses preauthenticated leaves
and a preallocated workspace. Mixed operations, late rejection, and full
validation across CPUs still need measurement. The signed secp256k1
example remains annex-free at 530 WU. The default P-521 example uses a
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
of a register at the loop ordinal. The proposed source table leaves those
values undefined.

The stream preserves the wire layout of a signature. Fixed-width fields
need no internal length prefixes. The per-instruction charges and the
witness-funded budget bound execution even for nested loops.

Wrapping addition and subtraction let a program perform arithmetic on
machine words using the existing numeric instructions. A program that
requires an exact signed sum must bound its operands or check for signed
overflow. The full product lets a program propagate carries when
multiplying multiword field elements. The standard 199-byte SLH-DSA
program instead uses bit fields, hash chains and Merkle paths. The
arithmetic study measures the two uses separately.
[Arithmetic measurements](studies/arithmetic/README.md)

Reserving each unused operation byte lets future soft forks assign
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
weight-backed starting allowance and 64-bit numeric rules are part of the
initial leaf definition. Increasing the allowance after activation could
admit spends that failed the active work limit. A network that had
already activated the earlier four-byte operand limit would need a new
leaf version to introduce the wider valid inputs by soft fork.

Earlier drafts encoded a visit count in the `REPEAT` operand. Programs
from those drafts must encode each count as the last ordinal by
subtracting one. The new bytes change the TapLeaf commitment and its
signature digests, so rebuild and sign affected spends again.

An earlier draft split the witness stream into 240-byte pages. Reframing
the same bytes as one witness element preserves the program, TapLeaf
hash and transaction signature digest when the annex is unchanged.
Changing witness serialization changes the wtxid. If the paged rules
were already active, deploying this format by soft fork would require
a new leaf version.

An earlier revision of this draft used `10` in family `b` for a
transaction signature check. Under this draft, reaching that operation
during the structural scan succeeds the entire leaf, even in an
unselected branch. Wallets using such draft programs must rebuild the
program and output commitment before funding. A network already enforcing
the old check would need a new leaf version to introduce these semantics
by soft fork.

Programs assembled for the earlier operandless `SIGSITE` format must
be reassembled and signed for the new program commitment.
Earlier drafts used Script numbers for arithmetic inputs and results.
Recompile affected programs, rebuild their output commitments, and
regenerate signatures. Format `00` preserves signed-magnitude fields at
an application boundary. Operation byte `2a`, previously experimental,
now encodes `LOAD32`. Both leaf identifiers are provisional.

### Program transport

The separate BIP 360 compression proposal lets a spender present an
encoded P2MR leaf. Under that proposal, P2MR authenticates the decoded
program before dispatching to the leaf interpreter. Register Script
applies its ordinary instruction and work rules to those program bytes.
Any integration must retain the physical input witness length for the
budget and routine result limit. The standalone RegScript verifier
accepts the raw program witness.
[P2MR program compression](p2mr-program-compression.md)

## Verification

At revision `e93dc658`, the executable Lean specification covers witness framing, TapLeaf
authentication, structural scanning, VM execution, and the work meter.
`CSource.ProgramReceipt.verifier_eq` proves that the source model of
the handwritten C `rs_verify` agrees with that specification on
acceptance, work spent, and work remaining for every transaction, input
index, and witness-item list. The proof assumes backed input spans,
a fully resident workspace, successful cleanup, matching host
services, and a 32- or 64-bit `size_t`.
[Public verifier theorem](lean/RegScript/CSourceProgramReceipt.lean) ·
[Implementation boundary](lean/README.md#handwritten-rs_verify)

Lean proves encode/decode properties of the current word, `LOAD32`, and
CompactSize representations. C/Python differential tests cover arithmetic,
marshalling and routine execution in this revision. Extending the
full source-equivalence proof to this revision is open.

The earlier Lean opcode and layout proofs cover the ordinary instructions,
control flow, and expanded signature-site indices. Wallet authors
can also prove acceptance properties about a specific leaf. For
example, the signed key-hash template requires a matching public key
and a signature over the authenticated input digest for any chosen
20-byte key hash. Bitcoin's surrounding validation supplies spent
outputs and checks transaction and block validity.
[Opcode coverage](interpreter/proofs/README.md#opcode-coverage) ·
[Wallet safety theorems](lean/README.md#what-the-theorems-establish)

## Reference Implementation and Test Vectors

The reference interpreter authenticates and scans the leaf, executes
programs with no success marker, and reports the charged work. Its
transaction context receives the spent outputs and transaction
aggregates from the caller.
[Python interpreter](demo/register_vm.py) · [C11 interpreter and memory bound](interpreter/README.md) ·
[Indexed hashing](demo/indexed_hash.py) ·
[Policy values](demo/register_policy.py) · [Transaction checks](demo/register_auth.py)

These scan vectors assume an authenticated register leaf and one empty stream item.

| Program bytes (hex) | Result |
| --- | --- |
| `b0 14 11 03 01 b0 13 20 f0` | Succeed. The false arm contains `SUCCESS`. The true arm's failing `VERIFY` never executes. |
| `b0 00 01 f0 b0 13 20` | Fail during execution. The `f0` is a one-byte literal, and `VERIFY` receives the empty string. |
| `b0 00 02 f0` | Fail during the scan. The two-byte literal is truncated. |
| `f0 b0 00 02` | Succeed at the first byte. |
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

From the repository root, replay the 199-byte verifier with
`python3 demo/register_stream.py --bip`. Its unpadded
signed example uses an 8,222-byte input witness. Its 871 instructions
spend 5,884 units, leaving 27,660. The funded example uses the earlier
annex size and spends 5,950 units under this tariff.
[Signed vector](demo/vectors/fips205_scalar_199_spend.json) ·
[Branch and stack tests](demo/test_register_control.py)

### Signed spending policy examples

These depth-one spends combine [timelocks](#timelocks), branching and
Schnorr signatures with the standard SLH-DSA-SHA2-128s verifier or a
26-chain, radix-32 one-time Winternitz (WOTS) verifier with digit sum 543. Each witness
includes the stream, program and control block and funds execution
without an annex. [SLH-DSA verifier](slh-dsa-sha2-128s-script.md) ·
[One-time Winternitz verifier](one-time-wots.md)

| Spending condition | Program bytes | Serialized witness bytes |
| --- | ---: | ---: |
| Standard SLH-DSA-SHA2-128s | 199 | 8,222 |
| `TIMELOCK ABS_HEIGHT 1` and SLH-DSA-SHA2-128s | 202 | 8,225 |
| `TIMELOCK ABS_TIME 1700000000` and SLH-DSA-SHA2-128s | 209 | 8,232 |
| `TIMELOCK ABS_HEIGHT 1`, WOTS and exactly two of three Schnorr cosignatures | 246 | 864 |
| WOTS, or Schnorr recovery with `TIMELOCK REL_BLOCKS 2` and a SHA-256 hashlock | 188 | 677 (WOTS), 354 (recovery) |
| WOTS, or Schnorr recovery with `TIMELOCK REL_TIME512 2` and a SHA-256 hashlock | 188 | 677 (WOTS), 354 (recovery) |

Prefixing the standard verifier with `b0 11 11` adds `TIMELOCK ABS_HEIGHT 1`.
The first `11` selects the absolute height mode and the second selects
the one-byte constant with value 1. The extra dispatch raises the
maximum work for a valid signature to 7,702 units. The witness funds
8,796 units.

The absolute-time example prefixes the verifier with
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
digest of a 32-byte preimage and the HASH160 of the supplied x-only key.
It reads the 64-byte signature directly and enforces `BIP340SCHNORR`
on secp256k1 over the `SIGHASH DEFAULT` digest.
[Signed policy tests](demo/test_register_policy.py)

A minimum threshold tests whether the verified signature count falls
below its target with `LT` and negates the result with `NOT`.
A range `lo ≤ x < hi` combines `NOT(x < lo)` and `x < hi` with
`BOOLAND`. Intermediate results can be reused from named registers,
indexed on the result stack with `PEEK` or `TAKE`, or saved and
restored with `TOALT` and `FROMALT`. Descriptor translation, witness
synthesis and Miniscript type and satisfaction analysis remain
compiler work. [Miniscript policy fragments](https://github.com/bitcoin/bips/blob/master/bip-0379.md#translation-table)

Run the signed spends from the repository root with
`python3 -m unittest discover -s demo -p test_register_policy.py`.
