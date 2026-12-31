# Carry propagation and instruction choices for Finney-384

The published verifier uses two nested `REPEAT 6` loops and the existing
64-bit `MUL`. The inner loop multiplies one pair of limbs, adds the
accumulator word and incoming carry, and passes the high word to the next
cell. The same loop body handles all 36 cells. The prior compiler visited
256 limb pairs per field product. The signature, table geometry and
43,940-byte argument stream are the same size in every row below.
[Signed fixture and replay](finney384.md#replay) · [Row multiplication](../demo/finney_mul.py)

The tables retain the framing and work charges of the paged draft for
comparison. The current signed six-limb spend uses one stream element.
[Current measurements](finney384.md#measured-spend)

## Carry layouts under the paged draft

Each transaction is a freshly signed self-transfer with the same key and
16-bit lookup windows. The isolated addition computes $G+2G$ in the VM
and includes six coordinate reads and two page debits in its work.
The code-size column counts just the addition routine.

| Field product | Addition code | Isolated addition work | Verifier bytes | Signed transaction weight |
| --- | ---: | ---: | ---: | ---: |
| Sixteen 24-bit limbs, accumulate columns | 6,092 | 12,606 | 303,589 | 623,875 WU |
| Six 64-bit limbs, split products into 32-bit columns | 5,719 | 7,849 | 285,312 | 390,792 WU |
| Six 64-bit limbs, propagate carries row by row | **2,294** | **7,646** | **117,487** | **380,835 WU** |

The column version already saves most of the work. The row version also
makes the multiplier compact. Each row executes the same inner body six
times. As each accumulated word is consumed, the next multiplicand limb
becomes available at the same stack depth. The 49 additions
still occupy 112,406 encoded bytes in the published verifier.

The later [modular arithmetic study](finney-modular/README.md) measures
wide subtraction and multiplication, direct signature verification, and
the cost of authenticating precomputed points.

## Which general instructions help?

Each experiment below checked a complete signed spend in an interpreter
with the stated rule changes. The signers recomputed the digest for the
changed leaf and annex. Counts per block use the measured complete
transaction weight and a 4,000,000-WU budget. The instruction prices are
assumptions for comparison and would require native calibration.

| Row verifier and experimental instructions | Verifier bytes | Annex bytes | Work | Transaction weight | Spends/block |
| --- | ---: | ---: | ---: | ---: | ---: |
| Published rules | 117,487 | 218,801 | 379,493 | 380,835 WU | 10 |
| Longer `REPEAT` body | 6,129 | 331,155 | 380,469 | 381,829 WU | 10 |
| `WORD` | 90,684 | 123,385 | 257,287 | 258,616 WU | 15 |
| `WORD` and longer `REPEAT` | 5,582 | 209,422 | 258,197 | 259,549 WU | 15 |
| `WORD` and `MULACC` | 83,187 | 95,895 | 222,295 | 223,629 WU | 17 |
| `WORD`, `MULACC` and `SPLIT` | 82,452 | 93,120 | 218,777 | 220,119 WU | 18 |

**Word conversion has the strongest case across applications.** The
`WORD` trial accepts zero through eight unsigned wire bytes, with byte
order selected in the instruction. It returns the ordinary signed
Script number with the same 64-bit pattern. The assumed cost is two
units including dispatch. It replaces repeated byte slices, endian
reversal and joins in the Finney compiler. The same conversion reduced
the 17-round Yukon radix-35 endpoint test from 2,223 to 2,019 work
units. In the RING verifier a fixed-message comparison reduced the code
from 589 to 577 bytes and work from 3,148 to 3,143. The 199-byte FIPS
program in that trial already passed digest bytes directly to its hash
instructions.
[WORD trial patch](finney-word.patch) · [Yukon endpoint](../demo/yukon_register_kernel.py) ·
[RING compiler](../demo/layered_ring_program.py) · [FIPS program](../slh-dsa-sha2-128s-script.md#script)

**A multiply-accumulate is the next arithmetic candidate.**
`MULACC` returns both words of the exact unsigned expression
`a*b + c + d`. Four 64-bit inputs can produce at most $2^{128}-1$.
At three work units including dispatch and both writes, one instruction
handles each row cell's multiplication and carries. In the isolated
addition with `WORD`, it reduced work from 5,152 to 4,438. A conventional
add-with-carry (`ADC`, carry-in 0 or 1 and two outputs) reduced it
to 5,038 at two units per instruction. `SPLIT` extracts the high and
low parts of a word at an immediate bit position from 1 to 63. At two
units it saved another 72 units per addition after `WORD` and
`MULACC`. The case for the latter arithmetic instructions comes
primarily from multiword computation.

**A longer counted loop addresses the repeated 2,294-byte routine.**
The current `REPEAT` body length is one byte. The trial used a
CompactSize body length in an experimental header, preserved the
four-level nesting limit, and charged the existing loop and dispatch
tariffs. One 49-iteration loop handled all windows and the final
correction. The program still committed to all 48 lookup roots.
It saved 111,358 script bytes under the row compiler, but transaction
weight rose by 994 WU. Witness bytes fund execution, and the smaller
program required a larger annex. A longer counted loop would serve
compact verifier encoding without introducing general calls or jumps.
The longest loop bodies in the current FIPS and RING verifiers occupy
98 and 107 bytes respectively and fit the one-byte length field.

To reproduce the `WORD` row, run the following in a separate checkout
at its recorded base. The weight and receipt use the original `50 + W`
allowance. The patch changes the experimental interpreter and
compiler together. In the published leaf its proposed opcode is a
reserved success marker. The generated trial spend has wtxid
`8583f45f698d31de1f8a02a5b6f09843372fafe5bc026b912c954165a4c9a95e`.

```sh
git worktree add --detach ../bips-word-replay 28d42a167b044a2a407120a55be6f814b40c22d6
cd ../bips-word-replay
git apply bip-pq-suite/studies/finney-word.patch
python3 -B bip-pq-suite/demo/finney_spend.py --generate
```
