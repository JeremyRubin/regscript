# Native cost of the opt-in extensions

The [44 measurements](extensions.csv) cover the [draft
instructions](../../register-script-introspection.md) and base controls.
The table shows median CPU time per executed instruction on macOS arm64
with Apple Clang 16.0.0 at `-O3`. Ticks include dispatch.

| Operation | Input | Ticks | ns/op |
| --- | --- | ---: | ---: |
| VERIFY | One true byte | 1 | 12.8 |
| COUNT | Empty bank | 1 | 18.8 |
| SPECSTR | SHA256IV | 1 | 15.6 |
| TRIM ALL | Empty bank | 1 | 12.6 |
| TRIM ALL | 520,000 live cells | 1 | 10.9 |
| TRIM | Two register counts, dropping 520,000 cells | 1 | 32.5 |
| TXGET | VERSION | 2 | 26.4 |
| TXGET | 34-byte output script | 6 | 31.4 |
| TXGET | 520-byte output script, varying index | 66 | 89.8 |
| LOADPATH | Eight siblings | 33 | 33.0 |
| LOADPATH | 128 siblings, varying index | 513 | 316.0 |
| PATH TAPBRANCH | One sibling | 7 | 974 |
| PATH TAPBRANCH | 128 siblings | 531 | 106,764 |
| SHA256STREAM UPDATE | 32 bytes, no compression | 4 | 57.2 |
| SHA256STREAM FINALIZE | Two 512-byte segments | 21 | 7,584 |
| HASH, portable C | Two 512-byte segments | 21 | 7,549 |
| HASH, Bitcoin Core | Two 512-byte segments | 21 | 689 |

`TRIM ALL` resets the count and first slot regardless of occupancy. Its cost
was comparable to a basic dispatch. Reading two counts added work.
Large `TXGET` and `LOADPATH` copies cost 1.36 and 0.62 ns/tick with
varying indices. This suggests room to investigate coarser copy charges
on hosts that can supply indexed, resident spans.

`SHA256STREAM FINALIZE` tracked portable `HASH` closely at 1024 bytes.
Both extension hash instructions use the [portable
continuation](../../interpreter/sha256.c), even with a host that
accelerates `HASH`. The Bitcoin Core control selected
`arm_shani(1way;2way)`. Each `TAPBRANCH` parent needs two physical
compressions because its saved tag prefix accounts for the third
logical block.

## Method and limits

The [harness](extensions.c) measures `rs_walk_step` with a single
encoded instruction. It includes decoding, metering, host adapters,
operand reads, result stores and resetting the reader and bank cursors.
It checks the scan and execution results, consumed bytes, dispatch count
and tick totals. Setup, scanning, authentication and parsing run outside
the timer or are supplied by fixtures.

The transaction callback borrows preindexed spans. Fixed-index cases
reuse the same bytes. Varying cases include setting the index register
and visit 1024 scripts or 512 paths with stride 317. These fixtures do
not force cache misses or include external storage. `TAPBRANCH` starts
at slot seven in a full 128-slot ring. Stream cases marked “after 63 B”
start with a pending partial block. The grouped pop expands a single
selector into 64 segments.

Each case warms up and calibrates a batch to about 2 ms. The CSV records
the batch size and quartiles across nine timed batches using
`CLOCK_THREAD_CPUTIME_ID`. Other builds were active. Core scheduling
and frequency can affect the results. These measurements describe one
host and cannot establish a portable execution bound.

## Reproduce

Use a C11 compiler, C++20 compiler and POSIX thread CPU clock.
From the repository root, run the following commands.

```sh
make -C interpreter -f ../studies/pricing/extensions.mk \
    CC=clang CXX=clang++ CFLAGS=-O3 measure-extensions
interpreter/build/pricing-extensions/measure-extensions > /tmp/extensions.csv
```

The [build](extensions.mk) uses the interpreter's [vendored Bitcoin
Core](../../interpreter/vendor/bitcoin-core/README.md) SHA-256 objects.
The selected implementation is printed to standard error. Use a fresh
`BUILD` directory if changing compiler flags or target architecture.
