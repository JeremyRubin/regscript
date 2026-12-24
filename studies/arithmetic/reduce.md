# Byte reduction costs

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
CU, a block reserving 4,000,000 CU has 16 million ticks. Multiplying
the largest 520-byte medians by 16 million gives 0.34 s with NEON,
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
