# Declared deques on Recursive Stwo and Finney-384

The original Recursive Stwo verifier in this study compresses to **5,866 bytes** in
4HALF, down from 6,054 bytes for the earlier routine verifier. Both
check the same 224,896 bytes of proof and hints. That earlier RegScript program
reserves 36,379 bytes for memory entries and 72 bytes for 18
cursors that track which entries to read. The C and Python interpreters
both check the program commitment and run the proof through leaf `0xda`.
[Compiler](stark/deque_compiler.py) · [Proof replay](stark/deque_replay.py) ·
[Measurements and timing samples](declared-deque-results.json)

## Recursive Stwo

The [current transport replay](../p2mr-program-compression.md#compression-measurements)
uses compact Zstd. Both interpreters agree on the verifier's
execution receipt and all 9,491 hash inputs. The transcript comparison
runs both resident kernels with the same tick balance. A separate
`rs_verify_spend` replay gives the native verifier the physical item and
decoded program to check the input allowance and page schedule against
the Python transaction verifier. Both layouts reserve
38,566 bytes for memory entries. The batched layout declares 22
program-wide cursors. Their 88 bytes of age storage are separate
from the memory slots. The scheduled plain-call item includes 23 bytes of
[page choices](stark/page-scheduling.md).

| Layout | Decoded B | Item B | Witness B | Weight WU | Default CU | Executed ticks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Batched | 106,075 | 5,844 | 230,751 | 231,129 | 230,915 | 701,718 |
| Plain calls | 190,626 | 17,724 | 242,631 | 243,009 | 242,795 | 686,360 |

The compiler shares cursor slots between setup and the repeated queries
when the slots refer to the same region. Each query sets an absolute
age on its first use of each cursor. Later reads can use signed deltas.
The compiler always encodes age zero as an absolute access and also uses
an absolute age when it fits in one byte and the delta would need more.
The compiler estimates each region’s compressed operand size with
level 20 Zstd, starting from the same ages as the encoder. Setup starts
at zero. Query entry treats each cursor’s previous age as unknown.

The arithmetic registers hold little-endian words. The compiler uses
`BYTEREV` around `SLICE` when extracting a numerical bit field because
`SLICE` counts from the most significant bit of the first byte.

Use Python 3.14, libzstd 1.5.7 and the [pinned fixture](stark/README.md#reproduce).
Each replay writes `spend.z16.hex` and its raw control `spend.hex`.
The file `program.z16` holds the body after the selector.

```sh
make -C interpreter native
python3 -B studies/stark/deque_replay.py "$STWO" --library interpreter/build/libregister_native.so --out build/deque-stwo
python3 -B studies/stark/deque_replay.py "$STWO" --library interpreter/build/libregister_native.so --plain-calls --out build/deque-plain
```

### Historical whole-stream comparison

| Verifier for the same proof | Decoded bytes | 4HALF stream bytes | Value storage in bytes |
| --- | ---: | ---: | ---: |
| GSR with function macros | 139,129 | 15,322 | — |
| RegScript result tape | 74,720 | 6,054 | 425,986 peak result storage |
| Specialized circular-history experiment | 86,284 | 5,456 | 117,911 including scratch and predictors |
| Declared deques, plain `CALL` | 224,506 | 18,901 | 36,379 for memory |
| Declared deques, `BATCH` | 107,333 | **5,866** | **36,451** for memory and cursors |

The tape, plain calls and `BATCH` all reproduce the same ordered sequence of 9,491 SHA-256 preimages and 16,278 compression blocks. Both interpreters reject 11 altered proof streams and two freshly committed programs with incorrect circuit roots. In a separate diagnostic verifier with 31,605 extra assertions, `BATCH` grows from the tape's 259,201 to 260,880 compressed bytes. Its memory region and cursor payload falls from the tape's 464,366 occupied bytes to 65,963 declared bytes. These storage figures exclude registers, program bytes, evaluator metadata and the witness. [GSR size controls](stark/ladder/README.md) · [Tape and specialized history controls](circular-buffers.md)

A plain call materializes each argument in a register with a constant or a memory read. `BATCH` moves that work into the operand encoding. An input names a cursor and gives the signed change in age since that cursor's previous read. The compiler gives frequently interleaved near and distant reads independent cursors, assigns frequently called routines the shortest IDs, and emits ordinary memory writes at the ends of routine bodies. Cursor state resets at each query visit. The compiler uses zlib to estimate address-stream costs while choosing the cursor partitions. Both published sizes and the externally decoded programs use 4HALF.

The earlier specialized experiment isolates the contribution of the deltas. Holding its schedule and output assignments constant, explicit memory region IDs plus absolute ages took 16,332 bytes under 4HALF. Keeping the explicit memory region IDs and using signed distance deltas took 5,663. The per-input region choice table reduced this to 5,579, and its constant-age entries brought it to 5,456. These four numbers compare encodings of the earlier experiment. The shipping candidate uses explicit bounded cursors and the general memory operations above.

The original replay verified the **5,866-byte 4HALF stream**, **5,867-byte
tagged program item** and **230,774-byte physical witness**. The
transaction weighs 231,152 WU. The pinned upstream decoder and release
decoder recover the same 107,333-byte program. The release C and Python
VMs record 720,818 ticks including 13,417 for entry, and reproduce the
original SHA-256 transcript. The timing study below starts at decoded
code. The three measured layouts have the following physical receipts.

| Stwo layout | Tagged item B | Physical witness B | Default CU | Executed ticks |
| --- | ---: | ---: | ---: | ---: |
| Batched | 5,867 | 230,774 | 230,938 | 720,818 |
| Plain calls | 18,902 | 243,809 | 243,973 | 709,348 |
| Batched diagnostic | 260,881 | 485,790 | 485,954 | 1,456,007 |

[Historical presentation](stark/4half.md) · [Reference decoder and fixture pins](stark/ladder/README.md)

### Native verification time

The [normalized-operation study](normalized-ops/README.md) measures both
Stwo layouts under a proposed block cap and compares the time to check
each proof with the operations reserved before execution.

| Raw authenticated program | Median ms, first pass | Median ms, reversed RegScript order |
| --- | ---: | ---: |
| GSR macro | 28.66 | 26.92 |
| Result tape | 10.92 | 10.89 |
| Deques with plain calls | 14.63 | 13.40 |
| Deques with `BATCH` | **12.05** | **11.48** |

Each process rotated all four verifiers through nine batches of 16 validations per verifier, including leaf authentication and all proof hashes. The Apple M4 ran the pinned optimized GSR macro implementation and the same C library for all three RegScript programs, with hardware-accelerated SHA-256 and user-initiated thread priority. These were shared-machine runs with concurrent workloads and variable batch timings. `BATCH` took less wall time than GSR and plain calls in both pass medians. The result tape remained faster. External 4HALF decoding is outside these times. [Benchmark driver](stark/native_bench.cpp) · [Individual batches](declared-deque-results.json)

## Finney-384

Each row uses a new P2MR commitment and a fresh signature. Both VMs accepted all 18 spends and rejected each modified scalar, early Merkle sibling and late Merkle sibling. The table gives 4HALF stream bytes for the same root-checking policy across storage layouts. [Finney compiler and replay](finney-ring/deque_replay.py)

| Digits | Root checks | Bounded LIFO | Explicit ring reads | Fused ring operands |
| --- | --- | ---: | ---: | ---: |
| 8 bits | Individual | 4,166 | 4,176 | 4,172 |
| 8 bits | Blocks of four | 4,064 | 4,077 | 4,074 |
| 8 bits | Folded | 865 | 880 | 875 |
| 16 bits | Individual | 2,514 | 2,524 | 2,522 |
| 16 bits | Blocks of four | 2,484 | 2,494 | 2,488 |
| 16 bits | Folded | 871 | 889 | 883 |

With 16-bit digits and four roots per block, fused operands add four encoded bytes over LIFO and reduce dispatches from 145,768 to 134,154. The fused layout reserves 584 bytes. The straightforward LIFO control uses 4,112 because its alternate memory region accommodates a 96-byte shift register and shorter temporaries at a fixed stride. Individual-root LIFO uses 2,142 bytes and the corresponding rings use 488 bytes. A compiler can split heterogeneous LIFO values into separate typed memory regions.

For the 16-bit four-root case, we decoded 4HALF, authenticated the depth-one leaf, calculated the actual sighash and verified the signed program in C. In 30 rotating batches of four validations after six warm-up batches, the median thread CPU times for LIFO, explicit ring reads and fused ring operands were 6.20, 5.88 and 5.63 ms. The median paired change from LIFO to fused was −7.6% in thread CPU time. These times include decoding and use the raw program's work allowance. Under the historical tariff the 2,488-byte fused stream spent 233,719 work units against a compact witness allowance of 186,536. Under the release schedule that execution needs 61,177 CU against a 46,634 CU default. The packed four-root example declares 62,000 CU in a
73,333-byte program. The compact Zstd item occupies 2,366 bytes
and the witness 46,347 bytes. Both VMs verify its signature in 178,660 ticks.
The historical timings use the original program.
[Funded physical replay](finney-ring/README.md) · [Earlier direct-compiler benchmark](finney-ring/README.md) · [Per-program counters](declared-deque-results.json)

## Reproduce

For the original measurements use revision `1540d5c5`, a pinned GSR checkout and the published `s4h_header.py` decoder as described in the Stwo ladder. The Python scripts build the local 4HALF encoder. The Finney script derives the public window tables from the fixture key. [GSR revision and decoder setup](stark/ladder/README.md)

```sh
make -C interpreter native
python3 -B studies/stark/deque_replay.py "$STWO" --library interpreter/build/libregister_native.so --reference-decoder build/ladder/s4h_header.py --out build/deque-stwo
python3 -B studies/stark/deque_replay.py "$STWO" --library interpreter/build/libregister_native.so --reference-decoder build/ladder/s4h_header.py --plain-calls --out build/deque-plain
python3 -B studies/stark/deque_replay.py "$STWO" --library interpreter/build/libregister_native.so --reference-decoder build/ladder/s4h_header.py --diagnostic "$STWO/recursive-stwo/build/differential.json" --out build/deque-diagnostic
python3 -B studies/finney-ring/deque_replay.py --window-bits 16 --library interpreter/build/libregister_native.so
python3 -B studies/finney-ring/deque_replay.py --window-bits 8 --library interpreter/build/libregister_native.so
```
