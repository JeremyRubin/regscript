# What the Stwo verifier executes

The current compiler emits 68 routine definitions with 186 ordinary
RegScript instructions between them. The frozen proof invokes the
routines 64,532 times and dispatches 254,569 body instructions.
The four most frequent operations are comparison, branching, addition
and subtraction. Their counts measure dispatch frequency. Wall time
also depends on operand widths and the cost of each operation.
[Compiler](compiler.py) · [Native timing and proof replay](README.md)

| Operation | Occurrences in definitions | Executed on the proof |
| --- | ---: | ---: |
| POLICY.IF | 12 | 41,820 |
| POLICY.LT | 16 | 39,752 |
| POLICY.ADD | 7 | 37,386 |
| POLICY.SUB | 8 | 26,499 |
| SLICE | 50 | 18,186 |
| POLICY.BYTEREV | 11 | 17,578 |
| JOIN | 8 | 13,476 |
| READ | 3 | 10,820 |
| HASH | 4 | 9,491 |
| POLICY.AND | 3 | 8,938 |
| POLICY.MUL | 2 | 8,598 |
| POLICY.TRUTH | 30 | 7,952 |
| POLICY.VERIFY | 4 | 7,366 |
| POLICY.NUMEQUAL | 1 | 1,998 |
| POLICY.MOVE | 6 | 1,800 |
| POLICY.NOT | 7 | 1,776 |
| POLICY.CONST | 9 | 513 |
| POLICY.EQUAL | 1 | 364 |
| POLICY.BOOLAND | 4 | 256 |

The static count includes both arms of every conditional. The dynamic
count includes only the selected arm on each visit. The outer schedule
also has 35,860 call sites, one repeated tail and one ordinal-dependent
selection. Those are instructions of the experimental routine leaf
and have separate work charges. The profiler counts the ordinary
RegScript operations inside the bodies. Its counts agree with an
independently instrumented native replay on this program.
[Routine leaf format](README.md#study-leaf-format) · [Profiler](profile_opcodes.py)

## Where the bytes went

| Bytes before transport | Earlier compiler | Current compiler |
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
the only consumer, the current compiler reads the already initialized
prime register and keeps the sum in the destination register. This
saves a further 603 compressed bytes and 10,447 executed calls, while
preserving the arithmetic and reduction check.
[Ordinary arithmetic lowering](../stwo.py) · [Compiler](compiler.py)

One remaining execution cost comes from the representation of field
products. For a value below 2⁶², the compiler uses
`2³¹ ≡ 1 (mod P)` to add its high and low 31-bit halves. RegScript
arithmetic uses little-endian ScriptNums, while the bit slicer takes
big-endian bit offsets. The product routine pads, reverses, slices and
reverses bytes to recover the high half before testing whether to
subtract the prime. These operations also serve other tasks, including
query-index extraction. The opcode counts alone cannot price a new
arithmetic instruction or establish how much time one would save.
[Word representation and measured shift control](words.md) ·
[M31 lowering](../stwo.py) · [Bit-slice semantics](../../../register-script.md)

To reproduce the inventory, set `STWO` to the pinned checkout in the
routine replay instructions and run from the repository root.

```sh
mkdir -p build/stwo-routines
python3 -B studies/stark/routines/compiler.py "$STWO" build/stwo-routines/program.bin
python3 -B studies/stark/routines/profile_opcodes.py "$STWO" build/stwo-routines/program.bin
```
