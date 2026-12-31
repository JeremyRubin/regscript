# Native cost of transaction reads, bank operations and SHA-256

The [52 measurements](extensions.csv) cover [transaction reads, bank
operations and SHA-256](../../register-script-introspection.md), with
`VERIFY` and `COUNT` as controls.
The table shows median CPU time per executed instruction on macOS arm64
with Apple Clang 16.0.0 at `-O3`. Ticks include dispatch.
These measurements predate the switch to little-endian numeric words.
The harness now writes the index and trim counts in little-endian
order. It also measures two new two-tick reads, `SPENDING_TOTAL` and
`TX_FEE`, using precomputed host values. The original CSV predates
these two fields.

| Operation | Input | Ticks | ns/op |
| --- | --- | ---: | ---: |
| VERIFY | One true byte | 1 | 7.13 |
| COUNT | Empty bank | 1 | 10.98 |
| SPECSTR | SHA256IV | 1 | 10.34 |
| TRIM ALL | Empty bank | 1 | 7.17 |
| TRIM ALL | 520,000 live cells | 1 | 7.22 |
| TRIM | Two registers, dropping 520,000 cells | 1 | 17.91 |
| TXGET | VERSION | 2 | 14.44 |
| TXGET | 34-byte output script | 6 | 17.48 |
| TXGET | 520-byte output script, varying index | 66 | 36.38 |
| LOADPATH | Eight siblings | 33 | 15.08 |
| LOADPATH | 128 siblings, varying index | 513 | 118.98 |
| PATH TAPBRANCH | One sibling | 7 | 409.00 |
| PATH TAPBRANCH | 128 siblings | 531 | 51,212.50 |
| JOIN | Two 32-byte segments | 11 | 24.35 |
| JOIN FRAMED | Two 32-byte segments | 13 | 27.91 |
| UPDATE from register | 32 bytes, no compression | 4 | 33.16 |
| FINALIZE from register | Two 512-byte segments | 21 | 3,211.15 |
| HASH, portable C | Two 512-byte segments | 21 | 3,209.20 |
| FINALIZE IV, portable C | Grouped pop of 35 × 16 bytes | 21 | 1,802.40 |
| FINALIZE IV FRAMED, portable C | Grouped pop of 35 × 16 bytes | 26 | 2,947.30 |
| FINALIZE IV FRAMED, portable C | 64 × 512 bytes | 546 | 98,192.43 |
| HASH, Bitcoin Core | Two 512-byte segments | 21 | 557.54 |
| FINALIZE IV, Bitcoin Core | Grouped pop of 35 × 16 bytes | 21 | 362.66 |
| FINALIZE IV FRAMED, Bitcoin Core | Grouped pop of 35 × 16 bytes | 26 | 565.42 |
| FINALIZE IV FRAMED, Bitcoin Core | 64 × 512 bytes | 546 | 17,343.39 |

## Framing and compression

Framing two 32-byte values adds 16 output bytes to `JOIN`, costing
two more copy ticks. Framing a grouped pop of 35 values adds 280
bytes, bringing the SHA-256 input from 560 to 840 bytes. This changes the
number of compression blocks, including padding, from 9 to 14. With
Bitcoin Core the measured cost rose from 363 to 565 ns. The largest
case here serializes 64 × 512 bytes plus 512 bytes of lengths, for
521 blocks. [Framing design](../../register-script-introspection.md#framing)

`HASH` is the short spelling of raw `SHA256STREAM FINALIZE` from the
literal IV. For resident operands, finalization from that IV calls the
host digest routine in both raw and framed modes. Bitcoin Core selected
`arm_shani(1way;2way)`. Register contexts, external-cell streams and
`TAPBRANCH` use the [portable implementation](../../interpreter/sha256.c).
Each `TAPBRANCH` parent needs two physical compressions because its
saved tag prefix accounts for the third logical block.

## Bank and transaction operations

`TRIM ALL` resets the count and first slot regardless of occupancy. Its
cost was comparable to a basic dispatch. Reading two counts added work.
Large `TXGET` and `LOADPATH` copies cost 0.55 and 0.23 ns/tick with
varying indices. This suggests room to investigate coarser copy charges
on hosts that can supply indexed, resident spans.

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
start with a pending partial block. A grouped pop expands one selector
into 35 or 64 segments. The 64 × 512-byte case repeats one resident
register using 64 separate selectors.

Each case warms up and calibrates a batch to about 2 ms. The CSV records
the batch size and quartiles across nine timed batches using
`CLOCK_THREAD_CPUTIME_ID`. A proof check was running. Core scheduling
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
