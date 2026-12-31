# Native cost of transaction reads, bank operations and SHA-256

The [54 measurements](extensions.csv) cover [transaction reads, bank
operations and SHA-256](../../register-script-introspection.md), with
`VERIFY` and `COUNT` as controls. The table shows median CPU time per
executed instruction on macOS arm64 with Apple Clang 16.0.0 at `-O3`.
Ticks include dispatch. The host supplies cached transaction totals.

| Operation | Input | Ticks | ns/op |
| --- | --- | ---: | ---: |
| VERIFY | One true byte | 1 | 5.62 |
| COUNT | Empty bank | 1 | 8.15 |
| SPECSTR | SHA256IV | 1 | 7.64 |
| TRIM ALL | Empty bank | 1 | 5.42 |
| TRIM ALL | 520,000 live cells | 1 | 5.44 |
| TRIM | Two registers, dropping 520,000 cells | 1 | 12.12 |
| TXGET | VERSION | 1 | 11.46 |
| TXGET | SPENDING_TOTAL | 1 | 11.40 |
| TXGET | TX_FEE | 1 | 11.00 |
| TXGET | 34-byte output script | 1 | 15.44 |
| TXGET | 520-byte output script, fixed index | 1 | 18.34 |
| TXGET | 520-byte output script, varying index | 1 | 25.12 |
| LOADPATH | Eight siblings | 33 | 12.83 |
| LOADPATH | 128 siblings, varying index | 513 | 87.54 |
| PATH TAPBRANCH | One sibling | 7 | 323.09 |
| PATH TAPBRANCH | 128 siblings | 531 | 40,609.18 |
| JOIN | Two 32-byte segments | 11 | 17.28 |
| JOIN FRAMED | Two 32-byte segments | 13 | 21.99 |
| UPDATE from register | 32 bytes, no compression | 4 | 26.39 |
| FINALIZE from register | Two 512-byte segments | 21 | 2,540.87 |
| HASH, portable C | Two 512-byte segments | 21 | 2,540.00 |
| FINALIZE IV, portable C | Grouped pop of 35 × 16 bytes | 21 | 1,451.35 |
| FINALIZE IV FRAMED, portable C | Grouped pop of 35 × 16 bytes | 26 | 2,316.04 |
| FINALIZE IV FRAMED, portable C | 64 × 512 bytes | 546 | 77,750.00 |
| HASH, Bitcoin Core | Two 512-byte segments | 21 | 440.65 |
| FINALIZE IV, Bitcoin Core | Grouped pop of 35 × 16 bytes | 21 | 287.14 |
| FINALIZE IV FRAMED, Bitcoin Core | Grouped pop of 35 × 16 bytes | 26 | 451.52 |
| FINALIZE IV FRAMED, Bitcoin Core | 64 × 512 bytes | 546 | 13,675.76 |

## Framing and compression

Framing two 32-byte values adds 16 output bytes to `JOIN`, costing
two more copy ticks. Framing a grouped pop of 35 values adds 280
bytes, bringing the SHA-256 input from 560 to 840 bytes. This changes the
number of compression blocks, including padding, from 9 to 14. With
Bitcoin Core the measured cost rose from 287 to 452 ns. The largest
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

A single `TXGET` copies at most 520 bytes. Cycling through 1,024
preindexed output scripts raised the cost of that copy from 18.34
to 25.12 ns per instruction. [`LOADPATH`](../../register-script-introspection.md#loadpath)
can copy up to 4,096 bytes and still charges four ticks per sibling
plus dispatch.

### Block validation budget

A separate run timed `rs_verify_spend` with nested `REPEAT` loops
and the [one-input host](../../web/wasm/one_input_host.h). Each row
gives the median thread CPU time of three runs. The input declared
`4,000,000 − 6,000 − 4 × serialized output bytes` compute units.
The larger transaction leaves fewer ticks for the loop.

| Repeated operation | Executions | CPU time |
| --- | ---: | ---: |
| `TXGET r2 TX_FEE` | 15,945,728 | 187 ms |
| `TXGET r2 OUTPUT_SCRIPT b0`, one 520-byte output | 15,929,344 | 324 ms |
| `TXGET r2 OUTPUT_SCRIPT i`, cycling through 256 such outputs | 13,692,928 | 329 ms |
| `XOR`, two 520-byte registers | 15,929,344 | 404 ms |
| `BYTEREV`, one 520-byte register | 15,937,536 | 413 ms |

The host indexed the transaction before the timer started. The timed
region included witness verification and execution. These numbers cover
one input on a resident validator. They exclude the rest of block
validation. The comparison assumes that each field lookup takes constant
time, even when a loop changes its index on every iteration.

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

## Reproduce the single-instruction measurements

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
