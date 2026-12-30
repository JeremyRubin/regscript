# Byte reduction costs

## Release verifier

The [generated reduction](../../interpreter/packed.h) handles all
six modes in 16-byte groups on x86 with SSE2 and AArch64 with NEON.
Unaligned reads stay within the two operands. The portable C switch
processes the final 0–15 bytes and runs on the entire input for other
targets. For squared distance and dot product SSE2 zero-extends byte
pairs to signed 16-bit factors before adding their products into
32-bit lanes. Even the sum of all lanes fits in 32 bits at 520 bytes.
The [Lean bound](../../lean/RegScript/ReleaseReduction.lean) applies
to the mathematical result. The [source check](../../lean/RegScript/Verifier/Reduction.lean)
covers both vector paths as text.

Compiling the portable implementation in `values.c` for x86-64 macOS
with Apple Clang 16.0.0 and Clang 21.1.8 gave the same loop reports.

| Optimization | Compiler-vectorized modes | Scalar modes |
| --- | --- | --- |
| `-O2` | None | All six |
| `-O3` | L0, L2SQ, LINF, DOT | L1, HAMMING |

The compiler sees a nullable right operand in the release loop.
The standalone benchmark below specializes that choice before the
loop. Its auto-vectorized numbers cannot price the release fallback.
With SSE2 enabled at `-O2`, the generated assembly includes `psadbw`,
`pmaddwd`, `pmaxub` and the parallel shifts used for Hamming counts.
The [native test](../../interpreter/packed_test.c) checks both sources
and all lengths up to 520. The x86-64 build passed under Rosetta.
Native x86-64 timing remains open.

Run the following on macOS to inspect the portable and SSE2 builds.
Use `make -C interpreter check-packed` on a native target to test
the platform-selected implementation.

```sh
mkdir -p build/reduce
for opt in 2 3; do
    clang -arch x86_64 -O"$opt" -std=c11 -U__SSE2__ \
        -Rpass=loop-vectorize -Rpass-missed=loop-vectorize \
        -S interpreter/values.c -o build/reduce/portable-"$opt".s
done
clang -arch x86_64 -O2 -std=c11 -S interpreter/values.c -o build/reduce/sse2.s
```

## Plain C experiment

The [alternate kernels](reduce-plain.h) let the compiler specialize
the two operand forms of L0, L2SQ, LINF, DOT and HAMMING before the
loop. For L1, a variable-length loop over two byte arrays gave Clang
`psadbw` with only four input bytes per load. A fixed inner loop over
16 bytes filled both inputs of the instruction. For a broadcast, one
16-byte array holds copies of the pivot. Advancing its pointer by zero
lets both forms share the same loop and the same 0–15 byte tail.

The expression `abs(x[i] - y[i])` works because C promotes both bytes
to `int` before subtraction. The largest L1 sum is 520 × 255 = 132,600,
which fits the `uint32_t` accumulator. Both operands are read-only.
The experiment uses no intrinsics, `restrict`, macros or loop pragmas.

At both `-O2` and `-O3`, Apple Clang 16.0.0, Clang 21.1.8 and MinGW
GCC 16.1.0 emitted `psadbw` for x86-64 and `vpsadbw` with `-mavx2`
in `values.c`. All three also vectorized both forms of the other five
modes. Clang still adds the two partial sums and transfers the result
to a scalar register every 16 bytes. The release SSE2 loop keeps the
running sum in a vector. A native x86-64 benchmark is needed to
compare their costs.

To inspect the experiment and run the packed tests on macOS, build a
temporary copy of the interpreter sources. The test passed with both
Clang versions on ARM64 and on x86-64 under Rosetta. GCC was checked
by inspecting assembly only.

```sh
d=build/reduce/plain
mkdir -p "$d"
cp interpreter/values.c interpreter/packed_test.c "$d/"
{
    sed -e '/^#if defined(__aarch64__)/,/^#endif/d' \
        -e '/BEGIN Lean: byte_distance/,$d' interpreter/packed.h
    echo '#include "reduce-plain.h"'
    echo '#endif'
} > "$d/packed.h"
clang -arch x86_64 -O3 -std=c11 -Iinterpreter -Istudies/arithmetic \
    -S "$d/values.c" -o "$d/values.s"
grep -B2 -A4 psadbw "$d/values.s"
clang -arch x86_64 -O3 -std=c11 -Iinterpreter -Istudies/arithmetic \
    "$d/packed_test.c" interpreter/memory.c -o "$d/test"
"$d/test"
```

## Resident verifier timings

The Apple ARM64 [baseline](../pricing/packed-baseline.csv) and
[NEON replay](../pricing/packed-neon.csv) measured preauthenticated
programs with 4,096 reductions on pairs of 520-byte registers. Each
program spent 4,377 ticks including setup and loop costs. The medians
below include the VM dispatch, operand reads and result writes.

| Mode | Baseline ns/tick | NEON ns/tick | Baseline at 16M ticks | NEON at 16M ticks |
| --- | ---: | ---: | ---: | ---: |
| HAMMING | 434.801 | 34.384 | 6.96 s | 0.55 s |
| L2SQ | 208.962 | 40.838 | 3.34 s | 0.65 s |

The last two columns extrapolate the measured rates to the block tick
limit. The runs reused hot operands and a workspace and shared the
machine with a Lean build. They predate SSE2 support and omit transaction
validation. The [block audit](../../validation-dos-audit.md) bounds how
many reductions can share the budget with other operations.

The one-tick price is provisional. Before fixing it, repeat the
[whole-verifier measurements](../pricing/README.md#packed-instruction-baseline)
on native x86-64 and ARM CPUs, including a build with both fast
paths disabled. Compare blocks dominated by full-width reductions
with blocks sharing the same effective weight between reductions,
hashing and signature checks. Report wall time as well as ns/tick
for each mix. A low average for one program can hide slow modes.
A future increase in value width requires new measurements and
a fresh accumulator bound.

## Standalone kernel results

The [standalone benchmark](reduce.cpp) measures six reductions over
hot, overlapping byte strings on Apple ARM64 (T8132, Apple Clang 16).
Each cell is the slowest median in nanoseconds across the six modes
and both operand forms at that length. [All 144 cases](reduce.csv)

| Bytes | NEON intrinsics | Compiler vectorization | Vectorization disabled |
| ---: | ---: | ---: | ---: |
| 15 | 3.61 | 3.31 | 5.34 |
| 32 | 2.15 | 3.30 | 10.20 |
| 35 | 2.41 | 3.56 | 10.84 |
| 47 | 4.14 | 4.83 | 14.48 |
| 64 | 3.04 | 5.42 | 19.80 |
| 128 | 4.73 | 9.49 | 44.55 |
| 511 | 21.98 | 34.36 | 162.16 |
| 520 | 21.18 | 35.70 | 164.13 |

NEON processes two 16-byte groups and three remaining bytes at length
35. Length 47 leaves fifteen bytes for the tail. At 520 bytes the
largest NEON median was the two-string squared distance. On the same
input the compiler-vectorized version was faster (14.78 vs 21.18 ns).

The draft charges one dispatch tick at every length. At four ticks per
CU, the 4,000,000 WU block limit permits at most 16 million ticks.
Multiplying the largest 520-byte medians by 16 million gives 0.34 s with NEON,
0.57 s with compiler vectorization and 2.63 s with vectorization
disabled. These projections allocate every tick to register reductions.
Loops can reuse the same encoded instructions even without compression.

Actual programs also pay for entry and loop control. Inline memory
sources cost the same as registers. The timings exclude VM dispatch, selector resolution, debit,
result encoding and storage. These projections estimate kernel time
only. Full VM measurements across CPUs remain necessary.

## Reproduce

Run from the repository root. The first build requires AArch64.
The other builds use the same portable loop with Clang's vectorizers
enabled or disabled. Each binary checks every length from 0 through
520 against a running reference before timing that mode. Input offsets
and broadcast bytes vary between calls. Each reported median uses nine
batches of 50,000 calls including loop and function call overhead.

```sh
mkdir -p build/reduce
clang++ -std=c++17 -O3 -DUSE_NEON studies/arithmetic/reduce.cpp -o build/reduce/neon
clang++ -std=c++17 -O3 studies/arithmetic/reduce.cpp -o build/reduce/auto
clang++ -std=c++17 -O3 -fno-vectorize -fno-slp-vectorize studies/arithmetic/reduce.cpp -o build/reduce/scalar
for variant in neon auto scalar; do
    build/reduce/"$variant" > build/reduce/"$variant.csv" || exit 1
done
```
