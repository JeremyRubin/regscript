# Byte reduction costs

## Release verifier

The [generated C](../../interpreter/packed.h) uses one implementation
on all targets. The dispatcher specializes L0, L2SQ, LINF, DOT and
HAMMING for paired inputs or a broadcast byte before the loop. A
broadcast uses a zero stride. Input spans may overlap.

L1 sums absolute differences in 16-byte groups. The bytes promote to
`int` before subtraction, so the difference lies in [−255, 255]. A
broadcast fills one 16-byte array and reuses it for every group and
the final 0–15 bytes. A variable-length loop alone gave Clang four
input bytes per load. The fixed inner loop fills both 16-byte inputs
of `psadbw` and needs no intrinsics, macros or loop pragmas.

At 520 bytes L0 and HAMMING fit in 16 bits (520 and 4,160), LINF in
eight bits (255), and L1, DOT and L2SQ in 32 bits (132,600 for L1,
33,813,000 for the products). The [Lean bounds](../../lean/RegScript/ReleaseReduction.lean)
apply to every prefix. The [source check](../../lean/RegScript/Verifier/Reduction.lean)
compares all nine functions with their Clang trees. The [native test](../../interpreter/packed_test.c)
checks both forms at every length through 520.

The [Sail execution proof](../../lean/sail/WalkExecAllReduction.lean)
covers the six linked RV64 loops. It checks the [L1 broadcast](../../lean/sail/ExecReductionL1Fill.lean),
[group and tail sums](../../lean/sail/ExecReductionL1Run.lean) and
[result serialization](../../lean/sail/ExecReductionWrite.lean).
The x86-64 and ARM64 results below come from compiler output and tests.

At `-O2` and `-O3`, Apple Clang 16.0.0, Clang 21.1.8 and MinGW GCC
16.1.0 emitted `psadbw` for x86-64 and `vpsadbw` with `-mavx2` in
`values.c`. All three vectorized both forms of the other five modes.
Clang still combines the partial sums in each 16-byte group. The
packed test passed with both Clang versions on ARM64 and on x86-64
under Rosetta. GCC was checked by inspecting assembly only. Native
x86-64 timing remains open.

Inspect the x86-64 output on macOS and run the native tests with
and without Clang vectorization.

```sh
mkdir -p build/reduce
for opt in 2 3; do
    clang -arch x86_64 -O"$opt" -std=c11 -Rpass=loop-vectorize \
        -S interpreter/values.c -o build/reduce/values-"$opt".s
    grep -B2 -A4 psadbw build/reduce/values-"$opt".s
done
make -C interpreter check-packed
make -C interpreter BUILD=build/scalar CC=clang \
    CFLAGS="-O3 -fno-vectorize -fno-slp-vectorize" check-packed
```

## Resident verifier timings

An Apple M4 run with Apple Clang 16 at `-O3` compared the same C
with both vectorizers enabled and with `-fno-vectorize -fno-slp-vectorize`.
It covered all six modes, register and memory inputs, paired and
broadcast operands, and lengths 511 and 520. Each program ran eight
loops of 256 iterations with 60 reductions per iteration. The largest
of five-run medians was 90.9 ns/tick with vectorization and 685.1
ns/tick without it. Both were paired memory HAMMING, at 511 and
520 bytes respectively. At 16 million ticks those rates project to
1.45 s and 10.96 s. These hot-workspace measurements shared the
machine with Lean builds and exclude transaction authentication.
They do not establish a time bound for other CPUs or devices.

For 520-byte register inputs, the table gives the median **nanoseconds
per REDUCE** across five runs. Each sample divides total verifier time
by 122,880 reductions. This includes setup, loop control and dispatch.
The paired form reads two registers. The broadcast form uses one
register and a literal byte.

| Mode | Paired | Broadcast | Paired, vectorization off | Broadcast, vectorization off |
| --- | ---: | ---: | ---: | ---: |
| L0 | 53.8 | 55.9 | 336.4 | 301.9 |
| L1 | 47.6 | 45.8 | 226.9 | 220.0 |
| L2SQ | 54.1 | 48.3 | 483.0 | 394.8 |
| LINF | 32.3 | 29.4 | 583.4 | 522.8 |
| DOT | 57.3 | 46.0 | 326.8 | 257.1 |
| HAMMING | 68.1 | 65.7 | 652.6 | 627.2 |

### Historical intrinsic comparison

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
on native x86-64 and ARM CPUs, including builds with vectorization
disabled. Compare blocks dominated by full-width reductions
with blocks sharing the same effective weight between reductions,
hashing and signature checks. Report wall time as well as ns/tick
for each mix. A low average for one program can hide slow modes.
A future increase in value width requires new measurements and
a fresh accumulator bound.

## Historical standalone kernel results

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
