# Do CHAIN and PATH still earn their opcodes?

The [current SLH-DSA program](../../slh-dsa-sha2-128s-script.md) takes
**167 bytes** with `CHAIN` and `PATH`. Its 8,062-byte depth-one witness
includes the signature and no key opening. The ordinary hash loops in
this study still use a 128-byte key opening.

At revision `e595ccf3`, both programs used that opening. The verifier
took **185 bytes** with `CHAIN` and `PATH` or **257 bytes** with ordinary
hash loops. The depth-one witness grew by 74 bytes. The larger program
added 72 bytes and its CompactSize length grew from one byte to three.
[`CHAIN`](../../register-script.md#op-chain) · [`PATH`](../../register-script.md#op-path)

In the timing study at revision `1540d5c5`, the earlier 197-byte
verifier took **88 µs** on the benchmark signature. The smallest
ordinary replacement took **283 µs**. A larger replacement that
reused the SHA-256 state after hashing a common prefix took **191 µs**.
These timings support keeping both opcodes. The benefit of `PATH`
depends on how much work the application spends checking Merkle paths.

A separate comparison measures the cost of charging each invocation for its own operand sizes or for the largest legal loop. [Pricing and static bounds](pricing.md)

## Full witnesses at revision `e595ccf3`

The ordinary FIPS verifier uses a shared routine to pop the running
node from memory, read a sibling and hash the pair. A second loop
advances each Winternitz chain with `HASH`. The table preserves the signed controls
and comparison grid from [that revision](https://github.com/JeremyRubin/regscript/tree/e595ccf32ec02aecb7a35e3dcabda6feaa99b64c).
RegScript uses raw programs. GSR and Simplicity use the smaller of their
raw and compact Zstd witnesses. The [live comparison grid](../../web/size-comparison.html)
uses the current verifier.

| Workload | RegScript with dedicated opcodes | RegScript with ordinary instructions | GSR | Simplicity |
| --- | ---: | ---: | ---: | ---: |
| SLH-DSA-SHA2-128s | 8,208 B | 8,282 B | 8,760 B | 12,580 B |
| Winternitz `0x04` | 673 B | 690 B | 956 B | 2,195 B |
| Winternitz `0x08` | 415 B | 432 B | 679 B | 1,847 B |

The ordinary `0x08` verifier declares 5,000 CU in its program. The
432-byte witness includes that declaration and needs no annex padding.
To sign and replay the three ordinary programs, use Node.js for the
playground assembler and an OpenSSL CLI with SLH-DSA support. The
[replay](ordinary_p2mr.py) checks each fresh signature, runs the
transaction and confirms that changing the last byte fails.

```sh
python3 -B studies/chain-path/ordinary_p2mr.py
```

## The same FIPS signature in two ISAs

The remaining measurements use revision `1540d5c5`, including its
interpreter, pricing and transport choices. Both instruction sets
verify the same SLH-DSA-SHA2-128s spend. The baseline is the 197-byte
program for leaf `da`. The experimental instruction set also lets a
program save the SHA-256 state after a prefix of whole blocks with
`MIDSTATE`. `FINAL` uses that state and the
rest of the input to finish the digest. The saved state holds 32 bytes
of SHA-256 state and an eight-byte count of bytes already processed.
[Compiler](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/current.py) · [Context implementation](../hash_routines_native.inc) ·
[FIPS 205](https://csrc.nist.gov/pubs/fips/205/final)

The first table selects the smallest program item under the historical raw/framed-LZ4 rule for each opcode choice. All these particular programs travel raw. W includes the argument stream, program, control block, item count and CompactSize lengths. The program crossing 252 bytes explains why adding 63 program bytes adds 65 witness bytes. Study CU is the smallest single-input reservation covering the recorded execution under the tested tariff. [Transport rule](../../p2mr-program-compression.md#deterministic-relay) · [Executed tariff](../normalized-ops/executed-work.md#proposed-executed-charge)

| FIPS implementation | Program B | W, bytes | Dispatches | Study CU | VM µs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Keep both | 197 | 8,220 | 871 | 2,183 | 88 |
| Current, replace PATH | 242 | 8,265 | 2,761 | 3,067 | 118 |
| Current, replace CHAIN | 215 | 8,238 | 10,571 | 6,525 | 247 |
| Current, replace both | 260 | 8,285 | 12,461 | 7,408 | 283 |
| Use midstate, keep both | 202 | 8,225 | 872 | 2,217 | 90 |
| Use midstate, replace PATH | 247 | 8,270 | 2,762 | 3,023 | 119 |
| Use midstate, replace CHAIN | 220 | 8,243 | 10,572 | 5,555 | 236 |
| Use midstate, replace both | 265 | 8,290 | 12,462 | 6,362 | 262 |

Each timing above uses the ordinary context importer. In the midstate rows the compiler explicitly prepares the seed. A wallet with optional midstate support can take the cheaper 197-, 215-, 242- or 260-byte current encoding under the historical LZ4 comparison. Raw/4HALF gives a 264-byte item for a different both-replaced midstate schedule. The 260-byte ordinary program still wins on size.

The next table instead selects the **lowest measured median time** per opcode choice, including the option of caching a decoded midstate per input. The two size columns give the actual physical item under each transport candidate for that same schedule. The search compared guarded loops, grouped rounds with shared or inline bodies, immediate-round decision trees and four Merkle-step layouts. Small timing differences between neighboring schedules are within the variation in individual batches. [All 50 rows and batch samples](fips-results.json)

| Operations available | Opcodes replaced | Raw/LZ4 item B | Raw/4HALF item B | Study CU | VM µs |
| --- | --- | ---: | ---: | ---: | ---: |
| Either ISA | Neither | 197 | 197 | 2,183 | 88 |
| Current | PATH | 256 | 258 | 3,027 | 114 |
| With midstate | PATH | 260 | 260 | 2,984 | 114 |
| Current | CHAIN | 387 | 329 | 5,061 | 176 |
| With midstate | CHAIN | 394 | 336 | 4,092 | 166 |
| Current | Both | 434 | 370 | 5,905 | 203 |
| With midstate | Both | 440 | 374 | 4,859 | 191 |

**CHAIN.** A single instruction in the program runs 245 WOTS lanes and performs 1,860 sequential rounds on this signature. Native code prepares the whole address prefix once per active lane, including its partial SHA block. It then copies the context, writes the counter and feeds back the truncated digest in one native loop. A compact ordinary loop visits 3,675 candidate rounds, testing the starting digit each time. A faster decision tree uses four comparisons per digit and embeds the round bytes. Both alternatives still enter the VM hash operation once per actual round. [Native chain](../../interpreter/openssl_hash.c) · [Replacement schedules](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/current.py)

**PATH.** Two instructions cover 14 FORS paths and seven XMSS paths. The ordinary replacement keeps the current node on the existing 35-slot memory region, reads a sibling, chooses child order from the low index bit, advances the parent index, encodes the height and hashes. A routine shares that step between the two tree heights. Inlining trades bytes for fewer calls. Rings already make storage bounded and efficient. Child ordering, address construction and per-level dispatch remain. [Memory fold](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/current.py)

**Midstate.** All 50 programs produce the same 2,116 ordered hash preimages, corresponding to 4,299 full-message SHA-256 compression blocks including padding. The native pair performs 2,669 blocks in the measured implementation by reusing prefixes inside `CHAIN`. An explicit seed context with both opcodes replaced performs only **2,187** blocks, yet even the fast version spends **191 µs versus 88 µs**. An aligned prefix operation accelerates the hashing part. It does little for interpreter control, per-hash operand decoding, or child ordering. The baseline and this fast replacement execute 871 and 6,611 dispatches respectively. [Block counts and transcript check](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/transcript.py) · [SHA-256 padding and chaining](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf)

## Other applications

The authenticated corpus contains 24 fixture/layout combinations. Twenty execute `CHAIN`, twelve execute `PATH`, eleven execute both, and the three Stwo layouts execute neither. These are related applications and multiple layouts of some applications. Four fixtures have addressed prefixes of at least 64 bytes. Compact WOTS uses a 17- or 19-byte prefix, and Finney uses an empty prefix. Neither provides a complete prefix block for the proposed midstate instruction at those sites. [Executed shapes and counts](corpus-usage.csv)

| Other application | Replacement | Raw/LZ4 item B, native → ordinary | Raw/4HALF item B, native → ordinary | Study CU, native → ordinary | VM µs, native → ordinary |
| --- | --- | ---: | ---: | ---: | ---: |
| WOTS-04 | Guarded chain | 97 → 113 | 97 → 113 | 179 → 699 | 9.4 → 29.6 |
| WOTS-08 | Guarded chain | 92 → 108 | 92 → 108 | 694 → 4,675 | 57.7 → 214.8 |
| WOTS-0e | Guarded chain | 97 → 113 | 97 → 113 | 153 → 1,115 | 8.5 → 54.5 |
| Finney-384, 16-bit fused | Two Merkle routines | 5,929 → 5,998 | 2,489 → 2,551 | 61,177 → 63,759 | 2,557 → 2,643 |

WOTS-08 also tests whether a better compiler can recover the runtime. Two faster schedules group rounds by the bits of the starting digit or look up counter bytes from fixed memory regions. In a separate matched run the native verifier took **61 µs**, the guarded loop **231 µs**, the grouped version **147 µs**, and the lookup version **141 µs**. The lookup cuts dispatches from 10,290 to 4,162, with a 581-byte framed or 530-byte 4HALF program, versus 92 bytes native. All 256 starting digits were checked against independent SHA-256 endpoints. [Schedules](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/wots_speed.py) · [Paired measurements](wots-speed.json)

Finney is the clearest case for the original intuition. Replacing 49 call sites with two routines actually reduces the decoded program from 87,888 to 87,847 bytes. External compression already captures much of the repeated native code, so the physical program grows by 69 bytes with framed LZ4 or 62 bytes with 4HALF. The replacement uses the original 584-byte memory allocation. Its 776 parent hashes account for part of a much larger verifier, and the measured whole-spend slowdown is 3.4%. [Finney lowering and raw results](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/corpus_ablation.py) · [Paired timings](corpus-ablation.json)

The draft-item sizes above describe the program itself. Funding can dominate the size of a spend. Under the historical `656 + 4W` per-input meter, native WOTS-08 fits its 419-byte witness. Its small guarded replacement needs 4,069 annex payload bytes to fund the same rounds. A fresh signature over the changed program and funded transaction produced a valid 4,507-byte serialized witness. For Finney, applying that historical rule to the 4HALF items and this fixed execution would require 11,793 and 14,315 annex bytes respectively. Changing an annex also changes the signed message. The current WOTS-08 program declares 695 CU in 94 bytes, with a 421-byte witness. [Funding and fresh WOTS controls](corpus-ablation.json) · [Input declarations](../normalized-ops/README.md#per-input-contributions-to-a-transaction-compute-ceiling)

## Measurement and reproduction

The FIPS C timing starts with decoded code, a preauthenticated leaf and a supplied transaction digest. It includes the VM structural pass, dispatch and native SHA-256 execution. Transport decoding, TapLeaf authentication, transaction hashing, process startup and workspace allocation are outside the timer. Each number is the median of nine rotated batches of 128 warm verifications on macOS arm64, Apple Clang 16, OpenSSL 3.6.2. The context-cache control is cleared at each verification. These are comparative measurements on a single host and signature. Faster encodings or interpreter optimizations may exist. The search covers the schedules above and one explicit 40-byte context design. An interface that also exports buffered partial blocks has different state and import costs.

A separate reference replay records and compares the entire ordered FIPS hash transcript for each timing row. The native check verifies the published spend with its real digest, then runs each changed program on the same fixed digest and signature. A second test generates a fresh key, commits to each actual program, signs its own transaction with OpenSSL and verifies with the native interpreter. Changing the randomizer, final sibling, committed code or transaction output fails. Reference and native work, dispatch, call and block counts agree. The stock and midstate C metering receipts use the raw program item. Each selected FIPS transport also satisfies the physical witness budget and decoded-size bounds. [Benchmark and signing checks](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/compare.py) · [Encoder round trips](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/packing.py)

The non-FIPS comparisons likewise hold the original proof and digest fixed. Both sides use the same timing fixture funding. The WOTS-04 and WOTS-08 guarded replacements and both faster WOTS-08 schedules also passed independent signing checks. Finney reuses the published proof and rejects each of the three established scalar or sibling mutations. The corpus counts come from authenticated release executions. [Fixture inventory](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/corpus_usage.py) · [Fixtures and mutations](https://github.com/JeremyRubin/regscript/blob/1540d5c5d56fc60146523ecb9d3d11aac428016a/studies/chain-path/corpus_ablation.py)

Run the original benchmark and pricing sweep at the pinned revision with assertions enabled and OpenSSL providing SLH-DSA-SHA2-128s. Place the large fixture builds under `build/unified-deque/` in that checkout or supply absolute paths to existing fixtures. Omitting those paths reproduces the ordinary application subset. [Generate the large fixtures](../normalized-ops/README.md#reproduce)

```sh
snapshot=$(mktemp -d)
git archive 1540d5c5d56fc60146523ecb9d3d11aac428016a | tar -x -C "$snapshot"
cd "$snapshot"
python3 -B studies/chain-path/pricing.py
python3 -B studies/chain-path/compare.py --output /tmp/fips-results.json
make -C interpreter bench
python3 -B studies/chain-path/wots_speed.py interpreter/build/regscript_bench
python3 -B studies/chain-path/corpus_ablation.py interpreter/build/regscript_bench \
    --finney-file build/unified-deque/blocks-fused.bin
python3 -B studies/chain-path/corpus_usage.py \
    --stwo-batch build/unified-deque/final-proof \
    --stwo-plain-call build/unified-deque/proof \
    --stwo-diagnostic build/unified-deque/diagnostic-proof \
    --finney-file build/unified-deque/blocks-fused.bin
```
