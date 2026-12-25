# What the Stwo verifier executes

At revision `03fb5cac0`, the fixed-word routine compiler for leaf
`0xf6` emits 99 routines containing 1,298 instructions. To check the
original Stwo proof, the verifier calls those routines 43,210 times and
runs 225,324 instructions inside them. It reads each of the 4,332 numeric
hints with one `LOAD32` and uses `BYTEREV` twice.
[Fixed-word replay and measurements](release.md) · [Word compiler](field_words.py)

The comparison column uses the earlier scalar ScriptNum compiler at
`e93dc658`. Its 68 definitions contain 186 instructions. The proof
executes 64,532 calls and 254,569 body instructions in this version.
The two columns differ in both arithmetic representation and outlining.
The counts measure dispatch frequency. Operand widths and the cost of
each operation also affect wall time.
[Scalar and outlined comparison](schedules.md)

| Operation | Fixed-word definitions | Fixed-word executions | Scalar definitions | Scalar executions |
| --- | ---: | ---: | ---: | ---: |
| POLICY.IF | 220 | 42,481 | 12 | 41,820 |
| POLICY.LT | 215 | 40,157 | 16 | 39,752 |
| POLICY.ADD | 215 | 35,458 | 7 | 37,386 |
| POLICY.SUB | 295 | 26,966 | 8 | 26,499 |
| HASH | 14 | 9,491 | 4 | 9,491 |
| SLICE | 90 | 9,414 | 50 | 18,186 |
| POLICY.AND | 52 | 8,954 | 3 | 8,938 |
| POLICY.MUL | 55 | 8,614 | 2 | 8,598 |
| POLICY.VERIFY | 9 | 7,366 | 4 | 7,366 |
| POLICY.TRUTH | 33 | 7,288 | 30 | 7,952 |
| READ | 2 | 6,488 | 3 | 10,820 |
| POLICY.LOAD32 | 1 | 4,332 | 0 | 0 |
| POLICY.TOALT | 24 | 2,872 | 0 | 0 |
| POLICY.FROMALT | 24 | 2,872 | 0 | 0 |
| POLICY.PACK | 3 | 2,848 | 0 | 0 |
| POLICY.MOVE | 16 | 2,806 | 6 | 1,800 |
| POLICY.NUMEQUAL | 7 | 2,686 | 1 | 1,998 |
| POLICY.NOT | 4 | 1,496 | 7 | 1,776 |
| POLICY.PEEK | 6 | 1,006 | 0 | 0 |
| POLICY.TAKE | 6 | 1,006 | 0 | 0 |
| POLICY.EQUAL | 3 | 364 | 1 | 364 |
| JOIN | 1 | 178 | 8 | 13,476 |
| POLICY.UNPACK | 1 | 178 | 0 | 0 |
| POLICY.BYTEREV | 1 | 2 | 11 | 17,578 |
| POLICY.CONST | 1 | 1 | 9 | 513 |
| POLICY.BOOLAND | 0 | 0 | 4 | 256 |

The static count includes both arms of every conditional. The dynamic
count includes only the selected arm on each visit. The older scalar schedule
also has 35,860 call sites, one repeated tail and one ordinal-dependent
selection. Those are instructions of the experimental routine leaf
and have separate work charges. The profiler counts the ordinary
RegScript operations inside the bodies. Its counts agree with an
independently instrumented native replay on this program.
[Routine leaf format](README.md#study-leaf-format) · [Profiler](profile_opcodes.py)

## Where the bytes went in the scalar ScriptNum compiler

| Bytes before transport | Original scalar compiler | Optimized scalar compiler |
| --- | ---: | ---: |
| Routine count, definitions and headers | 952 | 976 |
| Call tokens | 47,183 | 35,860 |
| References to earlier results | 78,036 | 63,095 |
| Literal operands, including their framing | 46,115 | 5,911 |
| Loop and selection | 19 | 19 |
| **Whole decoded program** | **172,305** | **105,861** |
| **Whole 4h stream** | **16,408** | **11,732** |

The earlier compiler reused routine bodies but gave each occurrence
of an identical calculation a fresh result. In the portion preceding
the query loop alone, sharing identical expressions removes 907 adds
and 930 reductions. When two sums get the same result number, their
reductions can share a result too. Sharing all pure operations brings
the stream to 12,335 bytes. Every proof read and assertion stays in
its original order.
[Controlled encoder measurements](../ladder/README.md) · [Compiler](compiler.py)

Field subtraction exposed a second cost. The source computes
`(x + P - y) % P` for `P = 2³¹ − 1`. The earlier compiler repeatedly
passed the four-byte prime as a literal, wrote the biased sum to the
result tape, then read it back to subtract. When the subtraction is
the only consumer, the optimized scalar compiler reads the already initialized
prime register and keeps the sum in the destination register. This
saves a further 603 compressed bytes and 10,447 executed calls, while
preserving the arithmetic and reduction check.
[Ordinary arithmetic lowering](../stwo.py) · [Compiler](compiler.py)

The scalar ScriptNum compiler pays an execution cost to divide field
products. For a value below 2⁶², it uses
`2³¹ ≡ 1 (mod P)` to add its high and low 31-bit halves. Its
arithmetic uses little-endian ScriptNums, while the bit slicer takes
big-endian bit offsets. The product routine pads, reverses, slices and
reverses bytes to recover the high half before testing whether to
subtract the prime. These operations also serve other tasks, including
query-index extraction. The opcode counts alone cannot price a new
arithmetic instruction or establish how much time one would save.
[Word representation and measured shift control](words.md) ·
[M31 lowering](../stwo.py) · [Bit-slice semantics](../../../register-script.md)

To reproduce the fixed-word columns, use the program emitted by the
[release replay](release.md#reproduce).

```sh
python3 -B studies/stark/routines/profile_opcodes.py "$STWO" build/stwo-live-words/program.bin
```

To reproduce the scalar columns, set `STWO` to the pinned upstream
checkout and run from the root of this repository at `e93dc658`.

```sh
mkdir -p build/stwo-routines
python3 -B studies/stark/routines/compiler.py "$STWO" build/stwo-routines/program.bin
python3 -B studies/stark/routines/profile_opcodes.py "$STWO" build/stwo-routines/program.bin
```
