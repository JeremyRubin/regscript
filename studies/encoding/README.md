# How much of the ISA is redundant?

The packed leaf uses the following encodings.

* **Remove the separate MOVE opcode.** Assembly keeps `MOVE` as a
  spelling of unframed `JOIN` with one scalar source. Both spellings
  take three bytes and cost one dispatch. A framed vector or a pop
  group still pays for vector traversal and output copying.
* **Pack ten operations into one family.** The [grouped ALU](alu.md)
  uses three bytes even for bank reads. Requiring an order for
  `ADD` alone buys no raw bytes.
* **Pack common operand combinations.** Unary operations share the
  second byte with a register selector. Small broadcast distances,
  zero-offset digits, slices, register Schnorr checks, `CHAIN` and
  `PATH` use short forms. `JOIN_BITS` stores the width in the high
  bits of its three fields. See the [wire format](../../register-script.md).

Against the grouped ALU revision at `b090f70e`, reassembly and re-signing
saved 429 decoded bytes across the examples and 352 bytes with per-program
transport selection. The batched Stwo verifier saved 317 decoded bytes.
Its compact item grew by one byte.

### Replaying earlier drafts

Use the assembler, signer and verifier from the same revision for each
measurement. The grouped ALU revision used `b0+dst 30` for `TXGET` and
`20+dst ff` followed by an ID for `SPECSTR`. A separate stream encoding
used `b0+dst 31`. All three byte pairs signal structural `SUCCESS` in
the packed layout. Testing acceptance alone could therefore count a
fee limit as passing without executing it. Reassemble affected programs,
regenerate their commitments and signatures, and check the execution
receipts when comparing layouts.

## Measured program sizes

The 58 signed examples include the feature tour. They contain 53 distinct
programs. Each example counts once. The second workload is the batched
Recursive Stwo verifier. Each instruction counts once at its physical
location, irrespective of execution frequency.

The baseline row gives absolute program bytes. Subsequent rows give
**changes in bytes**, with negative numbers indicating savings. The
minimum column takes the smaller of the raw program and the project's
compact Zstd item for each program separately, including the compact
selector. It omits funding checks, witness framing and all other items.

| Experiment | Examples raw | Examples minimum | Stwo raw | Stwo minimum |
| --- | ---: | ---: | ---: | ---: |
| Current, [ten grouped](alu.md) | 9,529 | 8,902 | 105,758 | 5,845 |
| Sort `ADD` | 0 | 0 | 0 | −1 |
| Sort all supported pairs | 0 | 0 | 0 | −8 |
| Ten four-byte operations | +66 | +62 | +949 | +17 |
| Four word operations, source order preserved | +14 | +17 | +64 | +4 |
| Ten operations, source order preserved | 0 | +10 | 0 | +89 |
| Ten operations, paired | 0 | +7 | 0 | +86 |
| Paired, also merge truth literals | 0 | +6 | 0 | +86 |
| [Ten direct](alu.md) | 0 | +5 | 0 | +3 |

The four-byte row expands the current operands using the earlier
instruction headers. All rows retain the current unary `JOIN`, literal
normalization and signed example data. The word-only row expands the
other six operations to four bytes. The four word operations cover 52
of 66 eligible sites in the signed examples and 881 of 945 in Stwo.
Counting each distinct signed program once leaves the same 66 sites.
The four-byte Stwo projection adds 945 operand bytes and another four
bytes when the assembler recalculates enclosing lengths.

### What sorting does

`ADD r3 r0 r1` and `ADD r3 r1 r0` currently encode as `83 00 01` and
`83 01 00`. Rejecting the second spelling leaves a hole. To save space,
the encoding must give that hole a purpose.

The ordering experiment sorts selector bytes for `ADD`, `NUMEQUAL`,
`EQUAL`, `XOR`, `AND`, `OR`, `BOOLAND`, `BOOLOR`, the factors of `MUL`,
the factors and separately the addends of `MULADD`, scalar/scalar
`REDUCE`, and register/register `VERIFY_EQUAL`. It keeps both reads.
The destinations of `MUL` and `MULADD` have distinct roles. A literal
`REDUCE` byte is a broadcast value. Vector selectors may consume memory.
None of those fields participate in sorting.

### Three-byte encodings

A primary family supplies a four-bit destination and leaves 16 payload
bits. The word-only proposal uses `80 + dst` with two seven-bit selectors.
The unused high bit of each selects the instruction. The first carries
bit 0 and the second carries bit 1 of the operation number, in the order
`ADD`, `SUB`, `NUMEQUAL`, `LT`. For example, `ADD r3 r0 r1` becomes
`83 00 01`. This scheme needs no canonicalization of operands.

For all ten operations, [packing.py](packing.py) assigns consecutive
ranges of operand pairs in the order shown in `GROUPS`. There are 112
scalar selectors. Preserving every ordered form takes
`10 × 112² = 125,440` codes, fitting two families (`8` and `f`). To fit
just one family, the search uses three observations.

1. In word positions, `b0` and the 16 zero-string selectors all mean zero.
   That leaves 96 distinct sources. No register, loop or bank read goes
   away. `SUB` and `LT` keep their ordered squares of 96 × 96 codes.
2. Pair `ADD/NUMEQUAL`, `XOR/EQUAL`, `AND/OR` and `BOOLAND/BOOLOR`.
   Given sorted indices `x ≤ y` in an alphabet of size `n`, use row
   `x`, column `y` for the first operation and row `y + 1`, column `x`
   for the second. This uses `n × (n + 1)` codes and preserves equal
   inputs in both operations. The total is 65,712, **176 too many**.
3. `AND x x` equals `OR x x`, including the output length. Likewise
   `BOOLAND x x` equals `BOOLOR x x`. In each pair use row `y` instead
   of `y + 1` and decode the shared diagonal as the first operation.
   This leaves **65,488 codes**, with 48 spare. Both reads still occur.
   Merging false literals and merging true literals only in boolean
   positions reduces the boolean alphabet to 82 and the total to 59,668.

For each paired layout the tests enumerate all 125,440 ordered inputs
before normalization, check the intended equivalence classes and dense
code ranges, and compare local values and debits with the Python VM in
one populated state. This finite check covers the selector mapping.
It does not prove interpreter equivalence for every runtime state.

### Trading secondary opcodes for shorter forms

An alternative to the grouped family would keep four-byte forms and
add short forms for common input pairs. Each `b0 + dst` secondary opcode
can encode 256 three-byte forms using the final byte. The solver chooses
at most one short form per operation. Each can use registers, registers
plus `b0`, all non-bank sources, or all sources. Word and truth literals
are normalized by type. Each designated pair can share a range or use
separate ordered ranges. A range may cross a secondary opcode boundary.

Dynamic programming maximizes static sites covered under that code budget,
then minimizes codes consumed and range count. These are independent
optima for the two workloads within this catalog. They do not predict
compact size or decoder cost.

| Secondary opcodes available | Example sites covered | Stwo sites covered |
| ---: | ---: | ---: |
| 1 | 17 | 354 |
| 2 | 26 | 618 |
| 4 | 35 | 945 |
| 8 | 49 | 945 |
| 16 | 59 | 945 |
| 29 | 66 | 945 |

The single-slot winners are `LT` on registers plus `b0` for the signed
examples and register/register `SUB` for Stwo. Neither is commutative.
The grouped ALU covers every site and leaves 128 secondary opcodes and
the `f` family available as structural `SUCCESS` markers.

## Removing instructions

[values.py](values.py) searches subsets of `MOVE`, `INVERT`, `AND`, `OR`,
`XOR`, `NOT`, `BOOLAND` and `BOOLOR`. Here `MOVE` represents the copy
operation encoded by unary `JOIN`. A register `NOT` or `INVERT` takes two
bytes. Other instructions in this grammar take three. With one scratch
register there are two smallest sets in this grammar.

| Replacement | Keep OR, INVERT, NOT | Keep AND, INVERT, NOT |
| --- | ---: | ---: |
| MOVE | 3 B | 3 B |
| AND | 17 B | retained |
| OR | retained | 20 B |
| XOR | 18 B | 20 B |
| BOOLAND | 9 B | 11 B |
| BOOLOR | 7 B | 9 B |

With no scratch register, the smallest set is `OR XOR INVERT BOOLAND`.
With a three-byte cap on each replacement only the `MOVE` spelling
has a replacement in this grammar. On canonical boolean
words, `AND`, `OR` and `XOR ... b1` can stand in for `BOOLAND`,
`BOOLOR` and `NOT`. On arbitrary strings, `03 AND 04` yields one zero
byte while `03 BOOLAND 04` yields the eight-byte word for one.

The search enumerates register states by bytes, then dispatches, then
scratch count. It assumes read-only register inputs, a distinct output
register available for intermediates and zero or one scratch register.
It compares final destination values. It excludes effects, control flow,
other instructions, ticks and in-place constraints.

* The byte grammar tracks presence and value independently at each bit
  for absent, zero and one inputs. It permits `z""`. Padding and
  inversion of unequal lengths are therefore visible.
* The logical grammar tracks width and the four possible input truth
  combinations. It permits `z""` and `b1`. Bitwise OR preserves truth
  on arbitrary strings. AND and XOR are admitted only on values known
  to have all bits except the low bit clear.

## Special cases outside the search

The following substitutions explain why deleting a primitive can make
programs larger. The examples assume adequate funding and an output
register available for intermediates.

| Current instruction | Alternative | Local tradeoff |
| --- | --- | --- |
| `MOVE d a` | `OR d a z""` | Both take three bytes and one tick. The assembler emits `JOIN d a` for `MOVE`. |
| `MUL lo hi a b` | `MULADD lo hi a b b0 b0` | Four bytes become seven and one tick is added. Preserve both destinations and their write order. |
| `NUMEQUAL r0 a b` | `SUB r0 a b` followed by `NOT r0 r0` | A difference modulo 2⁶⁴ vanishes exactly on equality. Three bytes become five and dispatches double. |
| `SPECSTR d SHA256IV` | `SHA256STREAM UPDATE d IV` | Two bytes become four. The hash-call count changes. |
| `PUSH m0 r1` | `MOVE push(m0) r1` | Two bytes become three. |

## Other opportunities

These are separate design candidates. The estimates count local
instruction bytes before relocation or compression.

| Candidate | Observation |
| --- | --- |
| Reuse short BREAD codes | Three short reads in the examples can already use inline selectors. Splitting the 16 bank tags evenly with BWRITE saves five bytes locally in the examples and costs one in Stwo. |
| Specialize SIGHASH DEFAULT | 62 of 73 sites. A one-byte default and three-byte fallback would save 51 bytes. Keep CODEPOSITION distinct. |
| In-place BYTEREV | 27 signed sites and 120 in Stwo. An implied register source saves one byte. |
| Repack MULADD | A four-bit high destination and four seven-bit sources fit in four bytes after the two-byte header. Saves two bytes across the examples. |

Some existing aliases only affect spelling or canonicality. For example,
`BREAD r0 m0 0` accepts `b0 40 00`, `b0 a0 00 00`, `b0 40 ff 00`
and `b0 a0 00 ff 00`. The long bank and long age choices are independent.
`VERIFY_EQUAL r0 z""` accepts a scalar or empty literal encoding.
An empty vector has no length prefixes even with `FRAMED`. One empty
**segment** does have a prefix. `HASH` already shares its bytes with
raw `SHA256STREAM FINALIZE` from the IV.

## Reproduction and limits

Use Python 3.14, Node.js, Clang and the [signed example dependencies](../../demo/README.md).
Run from the repository root.

```sh
python3 -B -m unittest discover -s studies/encoding
python3 -B studies/encoding/values.py
python3 -B studies/encoding/values.py --scratch 0
python3 -B studies/encoding/values.py --max-bytes 3
python3 -B studies/encoding/study.py --slots 1 2 4 8 16 29
python3 -B studies/encoding/study.py --unique
python3 -B studies/encoding/study.py build/stwo/program.bin
```

The last command accepts any set of decoded files as one workload.
For the Stwo row use the batched `program.bin` from
[deque_replay.py](../stark/deque_replay.py) with the
[pinned upstream fixture](../stark/replay.py). Its SHA256 is
`2c939d98e3213cee526512b51c633661f3aff64a017f0524a735965fbd53e0b4`.
Compact comparisons require programs within the resident size limit.

The [editor adapter](sites.mjs) checks byte-exact reassembly first.
It uses equal-size placeholders to recompute labels and container sizes,
then substitutes the proposed bytes solely for compression. The tool
never writes a rewritten spend. Program slices, absolute offsets,
signatures, budgets and page schedules can depend on the original bytes.
These measurements do not establish spend validity, a new consensus
rule or global minimality.
