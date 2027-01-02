# Charging CHAIN and PATH before their first hash

Charge `CHAIN` and `PATH` after reading their operands and before the
first hash. The operand sizes and round count give the full charge for
the instruction, so the node can reject an unaffordable call up front.
The node checks the block’s total reserved work when it admits each
transaction. Both checks can use the encoded program directly.
[Transaction and block reservations](../normalized-ops/README.md#per-input-contributions-to-a-transaction-compute-ceiling)

## Exact charge from lengths and counts

One compute unit funds four ticks. Let `B(x) = (x+72) >> 6` give the padded SHA-256 block count for an `x`-byte message. For example, 55 bytes take one block and 56 take two. Write `P` for prefix length in bytes, `w` for counter width and `n` for digest width. The table gives the variable loop charge. Dispatch, source reads, vector traversal and setup retain their respective charges. [Executed tariff](../normalized-ops/executed-work.md#proposed-executed-charge) · [SHA-256 padding, §5.1.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf)

| Operation | Loop charge in ticks |
| --- | --- |
| CHAIN, `r = end − start`, `p` prefix segments | `r × B(P+w+n) + ceil(max(r−1,0) × p / 8)` |
| PATH, `d` parents, optional initial leaf `f ∈ {0,1}` | `(d+f) × (B(P+2w+2n)+1)` |

The CHAIN expression gives exactly the earlier prepared-prefix charge plus the repeated-prefix surcharge. For a nonempty chain, `B(P+w+n) = floor(P/64) + B((P mod 64)+w+n)`. The earlier tariff charged complete prefix blocks once per active chain. The release adds those blocks on subsequent rounds and charges for revisiting fragmented prefixes. This prices a portable provider that hashes the full preimage and allows a validator to cache the prefix. On the full-preimage provider, 15 rounds over the same 64 prefix bytes took 0.64 µs with two spans and 4.14 µs with 62. [Provider measurements](../normalized-ops/executed-work.md#measurements-and-signed-spends)

A valid CHAIN vector contributes at most 62 spans. Even a grouped selector gives its exact span count in the program. The interpreter already sums the span lengths to enforce the 1,024-byte preimage cap. PATH reads the length of one scalar. Its mode byte gives the depth and leaf flag. Sibling values and left/right choices cannot change the price. Both rules add zero program bytes. There is no content scan or per-round meter update. Zero rounds, or a depth-zero path without a leaf hash, still incur the ordinary setup and operand charges. [Instruction semantics](../../register-script.md#addressed-hashing) · [C implementation](../../interpreter/hash.c)

## How much conservatism costs

The comparison used revision `1540d5c5` and the earlier exact PATH formula, `d × (B(P+2w+2n)+1) + f × (B(P+2w+n)+1)`. These are whole-input CU, including entry and unrelated instructions. “Charge to end” uses the actual prefix shape but substitutes `end` for the actual round count. “Maximum loop” charges the largest possible loop on every invocation of that opcode, leaving its setup and operand charges as measured. The columns compare prices on the same executions. [Comparison script](pricing.py) · [Signed receipts](../normalized-ops/executed-work.json)

| Spend | Exact | Charge to end | Three ticks per short hash | Maximum loop |
| --- | ---: | ---: | ---: | ---: |
| FIPS 205 | 2,183 | 3,363 | 2,369 | 394,302 |
| WOTS-08 | 694 | 1,332 | 1,586 | 25,272 |
| Finney-384 | 61,177 | 61,177 | 61,177 | 77,843 |

The largest loop charges are 6,304 ticks for CHAIN and 1,408 for PATH. CHAIN allows 255 rounds of 17 padded blocks with 62 prefix spans. PATH allows 127 parents and a leaf, each with at most ten padded blocks and one node-processing tick. Maximum dispatch, ordinary vector traversal and setup bring the totals to 6,330 and 1,427 ticks respectively. Inline memory reads are charged separately. These bound work in the tariff's units. Wall time depends on the provider and CPU. [SHA bounds](../normalized-ops/executed-work.md#what-can-be-maximized-exactly)

**The selected PATH tariff.** The release counts a flagged leaf at the parent rate. Then the entire loop costs `(d+f) × (B(P+2w+2n)+1)`. A parent message has exactly one more digest than a leaf, and that digest is at most 32 bytes. The two prices therefore differ by at most **one tick per invocation**, regardless of depth. Across all 24 fixture executions the substitution adds ten ticks in total, all in Yukon-FORS. The archived Yukon-FORS spend uses 3,595 ticks under that tariff. The [current signed program](../../yukon-register-signatures.md) spends 3,503 ticks.

**A simpler short-message rule.** A byte-aligned message up to 119 bytes takes at most two padded SHA-256 blocks. With at most eight CHAIN prefix spans, their repeated visits cost at most one more tick per round. PATH already charges one tick per node beyond its hash blocks. This permits a single charge of `3 × (end − start)` or `3 × (d+f)`. All addressed hashes observed across the 24 fixtures fit the rule. The largest observed CHAIN message was 102 bytes, the most prefix spans was five, and the largest PATH parent was 118 bytes. A language-wide cap would reject other currently legal shapes. Applying the short charge when the operands fit and the exact formula otherwise preserves those shapes but more than doubles the price of WOTS-08. The exact formula already uses the same length metadata. [Observed shapes](corpus-usage.csv)

**A tighter static limit for protocol authors.** WOTS-08 checks that its 16 starting digits sum to 2,040 before reaching any CHAIN. Every chain ends at 255. The full set therefore executes exactly `16 × 255 − 2,040 = 2,040` rounds, however the work is distributed across lanes. Each round takes one logical SHA block. With two prefix segments the revisit fee for one lane is `floor((r+2)/4)`, including at zero rounds. Across 16 lanes it is at most `floor((2040+32)/4) = 518` ticks. The remaining work in that study was 221 ticks. The entire verifier therefore fit **695 CU**, compared with 694 CU on the archived signature. The current signed program still declares 695 CU. It occupies 85 bytes including the two-byte contribution field and spends 2,755 ticks. Validators need only enforce the reservation and the executed debits. [WOTS compiler and checksum](../../demo/compact_wots.py) · [Signed release program](../../demo/vectors/deque/wots-08.json)

For general one-pass static analysis, use register-length ceilings and memory widths, allow up to the encoded end for an unknown start, take the more expensive conditional arm and multiply bounded loop bodies. Routine summaries allow reuse without unwinding calls. The earlier scanner applies these techniques to logical SHA work. A wallet can use protocol-specific invariants to tighten its declaration independently of the consensus interpreter. [One-pass scanner](../normalized-ops/README.md#one-pass-digest-reservation)

Run `python3 -B studies/chain-path/pricing.py` to print all 24 archived rows from the fixed corpus, including the tick adjustment for the selected PATH rate. The script also reports two sensitivity controls. The immediate-bound column allows 520 bytes per prefix span, caps the full message at 1,024 bytes and assumes start zero. Dataflow or literal selectors can improve that bound. The prepared-tail column models a different provider that absorbs the entire prefix once per active invocation, including any partial block, then clones the context for each hash. It prices full prefix blocks once and assumes up to 63 buffered bytes in each tail. This would require calibration against implementations of both opcodes. The release PATH implementation hashes each full preimage and its portable CHAIN fallback can do the same. Neither a new opcode nor a midstate provider is required for the release tariff. [Current hash operations](../../interpreter/hash.c) · [Accelerated CHAIN implementation](../../interpreter/openssl_hash.c)
