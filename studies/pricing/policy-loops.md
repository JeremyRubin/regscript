# Vectorizing truth tests and byte operations

The [candidate patch](policy-loops.patch) applies to the interpreter at
`e535e1ed`. It leaves the tick schedule and operand decoding unchanged.
The release still uses its original loops. Adopting the patch would
require updating the Lean source checks and the linked RV64 Sail proofs.

## Loop structure

- `NOT`, `VERIFY`, `BOOLAND` and `BOOLOR` share a truth test. A nonzero
  first byte still succeeds immediately. Otherwise a bytewise OR of the
  whole span gives zero exactly when every byte is zero. This includes
  the empty span. A final `0x80` counts as true.
- `XOR`, `AND` and `OR` choose the operation once and loop over the
  common prefix. Zero extension copies the longer operand's remaining
  bytes for `XOR` and `OR` and clears them for `AND`.
- The local result buffer is separate from both inputs. Qualifying
  only this output with C11 `restrict` lets GCC vectorize the binary
  loops at `-O2`. The two operands may refer to the same bytes. The
  interpreter writes the destination after computing the full result.

Apple Clang 16.0.0 and Clang 21.1.8 vectorized all six loops at `-O2`
and `-O3` on ARM64, x86-64 and x86-64 with AVX2. MinGW GCC 16.1.0
vectorized all six with AVX2 and all except `BYTEREV` with SSE2 at both
levels. Clang already vectorized `INVERT` and `BYTEREV` in the release.

## Resident verifier timings

Median nanoseconds per dispatch on Apple M4 with Apple Clang 16 at
`-O3`. Each of five samples runs eight warm verifications. Each program
executes the measured instruction 4,096 times. The denominator includes
the setup and loop dispatches. The host supplies preauthenticated inputs.
The final column disables both compiler vectorizers for the candidate.
Library calls can still use SIMD.

| 520-byte register inputs | Release | Candidate | Vectorizers off |
| --- | ---: | ---: | ---: |
| NOT, zero | 187.4 | 17.3 | 206.8 |
| VERIFY, last byte set | 185.2 | 12.5 | 200.0 |
| BOOLOR, both zero | 368.2 | 25.3 | 390.2 |
| BOOLAND, both last bytes set | 375.2 | 23.2 | 373.6 |
| BOOLAND, both first bytes set | 16.6 | 15.0 | 15.4 |
| BOOLAND, first nonzero at byte two | 16.0 | 23.9 | 364.1 |
| XOR | 278.9 | 31.1 | 198.7 |
| AND | 282.1 | 32.8 | 222.0 |
| OR | 287.1 | 30.6 | 216.6 |
| INVERT | 41.6 | 35.4 | 204.6 |
| BYTEREV | 31.0 | 30.3 | 193.2 |

The [39 measurements](policy-loops.csv) include 8- and 511-byte values
and unequal operands. The longest candidate median was 41.7 ns for
520-byte `XOR` with a one-byte right operand. The main regression is
early truth detection after the first byte, especially with vectorization
disabled. These measurements cover one CPU and a hot workspace.

## Reproduce

Run from the repository root with the [native dependencies](../../interpreter/README.md).
Use a fresh directory under `build` to keep the candidate separate.

```sh
study=build/policy-replay
mkdir -p "$study"
git archive HEAD interpreter web/wasm | tar -x -C "$study"
git apply --directory="$study" studies/pricing/policy-loops.patch
make -C interpreter CC=clang CFLAGS=-O3 BUILD="$PWD/$study/base" bench
make -C "$study/interpreter" CC=clang CFLAGS=-O3 bench
make -C "$study/interpreter" CC=clang BUILD=build/scalar \
    CFLAGS="-O3 -fno-vectorize -fno-slp-vectorize" bench
for bin in base interpreter/build interpreter/build/scalar; do
    python3 -B studies/pricing/packed.py --policy "$study/$bin/regscript_bench" \
        > "$study/$bin/policy.csv"
done
clang -O3 -std=c11 -Rpass=loop-vectorize -S "$study/interpreter/policy.c" \
    -o "$study/policy.s"
```

The [register alias tests](../../interpreter/conformance_cases.py) check
full results against the Python VM, including both orders of an unequal
pair. Run them against the candidate from the repository root.

```sh
make -C "$study/interpreter" CC=clang CFLAGS=-O3 build/libregister.so
python3 -B interpreter/conformance.py "$study/interpreter/build/libregister.so" \
    conformance_cases.InstructionCases.test_policy_values_and_register_aliases
```
