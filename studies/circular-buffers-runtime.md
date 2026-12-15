# Native runtime of bounded RegScript storage

These measurements use the prototype and fixtures at `b5947f6d`.
For the current declared-bank format, see the [Stwo replay](stark/deque_replay.py)
and [Finney replay](finney-ring/deque_replay.py).

On an Apple M4, the release Stwo proof took **9.59 ms with the tape and
10.08 ms with the fixed rings**, including ForHALF decoding and TapLeaf
authentication. The median within-batch cost of the rings was **0.55 ms
(+5.8%)**. The rings save 598 bytes on the wire. On this proof, that is
a wire and memory saving with a measurable CPU cost. The tape already
finds a result in constant time through an offset table. The rings also
provide constant-time lookup, with a different encoding of the operands
and different bookkeeping on each read and write.
[Size and memory comparison](circular-buffers.md) · [Timing data](circular-buffers-runtime-m4.json)

## Stwo

The C implementations ran the same proof, body interpreter and SHA backend.
The ring reader parsed widths, capacities, argument schemas and routing
operands on each validation. Both paths included the verifier's ordinary
structural scan, result-storage allocation, proof reads, metering and
authentication. Packed runs decoded the whole program into reusable output
memory and authenticated the recovered bytes. The code, proof and shared
VM workspace were already resident. The proof makes no signature checks.

| Release proof, OpenSSL SHA-256 | Tape median | Ring median | Median paired wall change | Median paired thread CPU change |
| --- | ---: | ---: | ---: | ---: |
| Already decoded | 9.407 ms | 9.985 ms | +6.27% | +6.35% |
| ForHALF decode and verify | 9.593 ms | 10.083 ms | +5.77% | +5.73% |

The four modes rotated in the same process, with user-initiated thread
QoS, eight warmup batches and 32 measured batches of four verifications
per mode. Rings took longer in all 32 paired batches, on both clocks.
The percentages are medians of within-batch ratios. Differences between
the independently computed table medians can differ from the paired
estimates. Both programs produced the published transcript of 9,491
hashes, 16,278 SHA compression blocks and 225,324 body dispatches.
Both rejected 11 altered proofs and two incorrect circuit commitments.
[Published proof and counters](stark/routines/release-m4.json)

The diagnostic verifier adds 31,605 assertions. In two runs with reversed
dataset order, its paired ring overhead was **6.8% raw** and **4.8% including
ForHALF**. The packed timings were noisier, with a middle half of paired changes
from −0.6% to +9.2%. The corresponding two-run release-proof changes were
+5.7% and +4.8%. These runs used 30 paired batches of 16 verifications.
The optimized ring advances a head cursor and uses a checked wraparound
subtract for lookups. In a further 17-batch raw control, the cursor version
took 9.94 ms and the remainder-indexed version took 10.03 ms.
[Timing data](circular-buffers-runtime-m4.json)

Standalone ForHALF decoding of the release program took **96.7 µs for the
6,054-byte tape stream and 94.2 µs for the 5,456-byte ring stream**.
The diagnostic streams took 2.97 and 2.99 ms respectively. This timer
includes reading the header, building the Huffman tables and writing all
output bytes into an existing buffer. The offline encoder is outside the
timer. [Native decode benchmark](stark/ladder/bench_decode.py)

### GSR on the same proof

The three-way run used Bitcoin Core's ARM SHA backend for all three
programs. Over two runs of nine rotating batches of 16 verifications, the
pooled raw medians were **24.77 ms for optimized macro GSR**, **10.31 ms
for release RegScript** and **11.22 ms for ring RegScript**. The median
paired GSR/ring ratio was **2.22**. GSR executed the published macro
Taproot spend and charged 1,327,381,156 varops. RegScript authenticated
its depth-zero P2MR spend and ran the same proof. This comparison starts
from the decoded witness programs. The ForHALF timings above use OpenSSL and
were obtained in a separate process. [Native comparison harness](stark/native_bench.cpp) ·
[GSR and release pins](stark/routines/release-m4.json)

## Flat spending paths

| Paths tested | Native storage mode | Median change across paths | Range of per-path median changes |
| ---: | --- | ---: | ---: |
| 22 | Infer the ring dimensions each validation | +0.82% | +0.07% to +2.10% |
| 22 | Reuse the inferred ring layout | −0.13% | −0.56% to +0.39% |
| 9 | Bounded main and alternate stacks, read declarations each validation | −0.64% | −1.10% to −0.11% |

Each path used its original signed bytes, native authentication, TapSighash,
structural scan and native cryptography. Both backends matched the published
work, dispatch and hash counters and rejected changes to the stream, program
and spent output. There were two independently shuffled runs, each with 17
paired batches of 128 verifications per mode. The ring case includes a native
layout scan or a precomputed-shape control. For bounded stacks, dimensions
were supplied outside the signed bytes and checked on access. Passing the
declaration separately holds the signing digest constant. The other 22
playground paths require no change of storage backend and were outside
this timing sweep. [Storage corpus](circular-buffers.csv) ·
[Per-path timings](circular-buffers-runtime-m4.json)

The broader size study also covers structural-scan examples, archived
signature profiles and small synthetic routine controls. Native timings
here cover the 31 storage-using playground paths, the two Stwo programs
and the published 16-bit Finney profile.

For FIPS 205, inferring the ring added **0.12 µs** on a roughly 180 µs
verification. For 26-chain WOTS it added **0.23 µs** on a roughly 20 µs
verification. The relative-timelock WOTS case added **0.41 µs**. For the
bounded stacks, individual runs of cold-signing WCT varied between 0.23%
faster and 1.06% slower. Changes of this size offer little evidence of a
throughput advantage.

## Finney-384

The measurements below preserve the original arithmetic program. A
subsequent matched compilation for bounded stacks and direct ring
arithmetic found that fused ring operands cut verification time by
7.5–8.8% on the four-root-block version, at a cost of four ForHALF bytes.
[Recompiled Finney verification](finney-ring/README.md)

The 16-bit verifier was signed for each candidate program. A second
control ran the original stack semantics on each candidate's own signing
digest and proof. All five modes used one native binary. Timing included
the declared layout or routing operands, real program authentication,
TapSighash, all 147,718 instructions, 827 hashes and 1,660 SHA blocks.
The transactions' aggregate hashes were precomputed. Two runs used 100
interleaved single-verification rotations each, with user-initiated QoS.

| Median per verification | First run | Second run |
| --- | ---: | ---: |
| Released stack verifier | 5.153 ms | 5.072 ms |
| Two bounded stacks | 5.109 ms | 5.006 ms |
| Six circular histories | 5.244 ms | 5.203 ms |

The histories took **3.70% and 4.02% longer** than the bounded stacks in
paired wall time. Thread CPU gave +3.72% and +4.12%. Relative to the old
stack engine on its own signed leaf, the ring engine took about 1.5%
longer. Timing started with the program in raw bytecode form.
A changed signature and a changed Merkle sibling both failed on each
candidate. [Signed layout experiment](finney_circular_buffers.py) ·
[Timing data](circular-buffers-runtime-m4.json)

The machine ran macOS 15.7.3 on ARM64. OpenSSL runs used Apple Clang
16 at `-O2` and OpenSSL 3.6.2. The Core SHA comparison used the pinned
macro GSR libraries and matching hardening flags for both RegScript
variants. All rates describe warm native execution on this machine.
The proof transcript checks and mutation controls ran outside the timers.
Work-unit calibration would also need measurements of worst-case programs.
