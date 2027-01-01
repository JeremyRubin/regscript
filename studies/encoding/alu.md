# One family for ten binary ALU operations

The [packed leaf](../../register-script.md) uses the grouped format for
all ten binary ALU operations. Each takes three bytes, including when
both sources read memory. The faster of the two grouped decoders
uses a 2 KiB lookup table. The
[arithmetic decoder](#table-vs-arithmetic) uses the same bytes with
less storage. The direct alternative changes
the encoding and adds a fourth byte for memory operands.

This is a breaking revision of the draft leaf. At `a6951291`, every
`80–8f` header caused structural `SUCCESS`. The old two-byte operation
headers now do the same. Reassemble and re-sign affected programs
before testing with the revised interpreter.

## Wire formats

Both layouts use `80 + dst` and the same operation numbers. The
destination nibble still allows all fifteen registers and `push(m0)`.

| Mode | Operation | Mode | Operation |
| ---: | --- | ---: | --- |
| 0 | ADD | 5 | OR |
| 1 | SUB | 6 | XOR |
| 2 | NUMEQUAL | 7 | EQUAL |
| 3 | LT | 8 | BOOLAND |
| 4 | AND | 9 | BOOLOR |

### Grouped, always three bytes

Split each selector into a group of eight and a three-bit index. Place
the loop ordinal `i` in the unused slot 15 next to `r14`. In word inputs
use `b0` for any literal zero. In boolean inputs use `b0` or `b1` for
literal false or true. Byte-string operations preserve literal widths.

For commutative operations only, swap the two selectors when the first
**group** is greater than the second. Within a group either order remains
encodable. This saves space without triangular ranking or exceptions
for equal operands. Even `AND d r0 r0` and `OR d r0 r0` remain distinct.
Both inputs are read, including any memory or ordinal validity checks.

| Operations | Groups per operand | Ordered group pairs used |
| --- | ---: | ---: |
| SUB, LT | 12 | 2 × 144 |
| ADD, NUMEQUAL | 12 | 2 × 78 |
| AND, OR, XOR, EQUAL | 14 | 4 × 105 |
| BOOLAND, BOOLOR | 11 | 2 × 66 |
| **Total** | | **996 of 1,024** |

For instruction bytes `8d x y`, index the table with
`32 × (x >> 3) + (y >> 3)`. Each 16-bit entry gives the operation and
two four-bit group numbers. Append the original low three bits of `x`
and `y` to the respective group numbers and map slot 15 back to `i`.
No data-dependent loop or division is needed.

[The table generator](../../demo/register_alu.py) places local pairs first. When both
normalized selector numbers are under 32, `x = (mode >> 2) × 32 + a`
and `y = (mode & 3) × 32 + b`. It fills the remaining slots in operation
and group order. Keeping these common selectors visible to the compressor
improved on the earlier [dense layouts](README.md#three-byte-encodings).

| Example | Grouped | Direct |
| --- | --- | --- |
| `ADD r3 r0 r1` | `83 00 01` | `83 00 01` |
| `ADD r3 r1 r0` | `83 01 00` | `83 01 00` |
| `ADD r3 r8 r0` | `83 00 08` | `83 08 00` |
| `SUB r3 r8 r0` | `83 08 20` | `83 08 40` |
| `BOOLAND r3 r0 r1` | `83 40 01` | `83 80 01` |

### Direct, three or four bytes

For non-bank selectors keep the original six low bits and put two mode
bits in each byte. Decode `mode = 4 × (x >> 6) + (y >> 6)`, then read
`x & 63` and `y & 63`. This preserves input order and all literal forms.

If either input addresses memory, use `8d (c0 + mode) a b` with the full
original selectors. The second byte distinguishes this case. The long
form requires at least one memory operand. Neither measured program set
uses memory selectors in these ten operations. The exhaustive test and
the benchmark's shuffled input include them.

## Extension space

The grouped layout uses 62,664 out of 65,536 payloads **per destination**.
The last 28 complete table slots give 1,792 unused payloads. Another 1,080
are unused indices in the boolean literal groups. Only the complete
slots give structural `SUCCESS`. After reading all three bytes, test
`x >= f8` and `y >= 20` in hex. A truncated instruction always fails
the scan. Unused boolean indices fail only on execution.

The direct layout leaves short modes 10 and 11 and extended tags
`ca–ff` unassigned. The grouped encoding leaves the whole `f` family
and 120 secondary operations available. These include the ten former
`bD` operations (`02`, `04–09`, `25–27`) and the old `MOVE` header
(`15`). Assembly now spells an unframed single-scalar `JOIN` as `MOVE`.

After activation, assigning new behavior to existing
[structural markers](../../register-script.md#scan-for-success) can
restrict the previously accepted set. Reclassifying an active operation
as `SUCCESS` can instead bypass an existing failure. Retain active forms
for an additive upgrade, or use a new leaf version for a replacement.
Freeze existing table entries before adding new ones. Regenerating a
different ordering would silently change old programs.

## Measurements

The [size comparison](README.md#measured-program-sizes) uses relocated
programs and the project compact encoder. On the previous examples at
`a6951291` the grouped projection saved 66 raw bytes and 31 bytes
after choosing the smaller presentation. Reassembling and re-signing
the 58 examples with the full revision, including unary `JOIN`, changed
the totals from 10,026 to 9,958 raw bytes and from 9,300 to 9,254 bytes
with the smaller presentation. For batched Stwo the projection saved
945 raw bytes and 18 compact bytes. Recompiling Stwo with the active
ISA saved the same 945 raw bytes and 19 compact bytes.
[Current verifier replay](../declared-deque-results.md)

[The C benchmark](alu_bench.c) reads a stream of prevalidated ALU
instructions. It extracts the operation, destination and both selector
bytes, advances the instruction pointer and adds the fields to a checksum.
It excludes structural validation, fetching operand values, dispatch,
execution and tick accounting. Each format uses its own operation IDs.
The four-op baseline runs on just the arithmetic subset.

| Apple M4, ns per decoded instruction | Four-byte | Four word ops | Grouped | Direct |
| --- | ---: | ---: | ---: | ---: |
| Signed examples, 66 sites (52 word) | 0.75 | 0.77 | 1.44 | 0.87 |
| Batched Stwo, 945 sites (881 word) | 1.07 | 0.76 | 1.37 | 0.73 |
| Shuffled selector pairs, 125,440 (50,176 word) | 1.01 | 0.77 | 1.51 | 1.23 |

The timing tables use the original workloads at `a6951291` with
Apple Clang 16.0.0, arm64, `-O3`, scalar loops. Each number is the
median of three runs. Each run takes the median of 11 samples of at least
eight million decodes. The short timings vary with load. For example,
grouped on the signed examples ranged from 1.34 to 2.24 ns. Treat these
as estimates of throughput on repeated streams. Whole-validator timings
and proof costs remain unmeasured.

### Table vs arithmetic

[The arithmetic decoder](alu_no_table.h) inverts the grouped encoding
with no table. The common case recovers the mode and both groups from
fixed bit positions. For other pairs it counts earlier unfilled cells
in the 32 × 32 grid, identifies the operation's range and reconstructs
the two group numbers. A fixed mask marks triangular row boundaries for
commutative operations. Both implementations share the code for the
low selector bits and the loop ordinal.

The benchmark feeds **identical three-byte instructions** to both
decoders. Its check compares all 1,024 entries, including the 28
unassigned slots, and compares every decoded field with Python across
125,440 ordered combinations. The timed loop uses prevalidated inputs.
These are repeated-stream throughput measurements on Apple M4 with
Apple Clang 16.0.0 at `-O3`.

| Stream | Sites | Table ns/op | Arithmetic ns/op | Arithmetic / table |
| --- | ---: | ---: | ---: | ---: |
| Signed examples | 66 | 1.40 | 2.11 | 1.51× |
| Batched Stwo | 945 | 1.33 | 1.90 | 1.43× |
| Shuffled ordered selector pairs | 125,440 | 1.29 | 14.09 | 10.90× |
| Shuffled bank pairs | 40,960 | 1.46 | 13.50 | 9.26× |

Each row reports the median of 12 run medians per decoder. Two
invocations each measured six pairs, alternating which decoder ran
first. Each run used the same 11-sample protocol described above. The
bank-only measurements were noisy. In the two invocations the respective
medians were 1.77 and 1.42 ns with the table, 16.44 and 13.24 ns without.

The simple bit extraction covers 65 of 66 signed sites and all 945 Stwo
sites. It covers only 17,920 of the shuffled ordered pairs and none of
the bank pairs. The latter two streams stress the more expensive cases.
They exercise decoding only, without touching an actual memory bank.
Timings do not bound worst-case validation or predict hardware wallet
performance.

The storage tradeoff is smaller than 2 KiB. Compiling a standalone
`unsigned lookup(unsigned row, unsigned col)` on the same arm64 target
produced the following object section sizes. The table version returns
`groups[row * 32 + col]` from the generated `uint16_t` array. The other
returns `calculated_group(row, col)`. Sizes from `llvm-size -A` include
text and read-only constants, excluding unwind records, alignment,
shared field extraction and the benchmark harness.

| Build | Table code + data | Arithmetic code + data | Space saved |
| --- | ---: | ---: | ---: |
| `-O3` | 20 + 2,048 B | 816 + 0 B | 1,252 B |
| `-Oz` | 20 + 2,048 B | 692 + 0 B | 1,376 B |

Prefer the table on this validation target. Both implementations use
the same wire format, so a device can make a different storage choice.

## Reproduce

From the repository root with the [study dependencies](README.md#reproduction-and-limits)
and Clang, use the optional [batched Stwo program](../stark/deque_replay.py)
for the last three commands.

```sh
python3 -B -m unittest discover -s studies/encoding
python3 -B studies/encoding/study.py
python3 -B studies/encoding/study.py build/stwo/program.bin
python3 -B studies/encoding/bench_alu.py build/stwo/program.bin
python3 -B studies/encoding/bench_alu.py --compare-groups build/stwo/program.bin
```

[The tests](test_alu.py) check all 125,440 ordered opcode and selector
combinations, every grouped payload, and relocation with mixed-width
memory reads. [The benchmark driver](bench_alu.py) generates the table,
compiles the native decoder in a temporary directory and checks each
decoded field against Python before timing. These finite checks cover
the operand encoding. They do not prove full execution equivalence.
