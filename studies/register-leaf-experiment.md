# A batched register leaf for the SHA2-128s verifier

This prototype verifies a standard SLH-DSA-SHA2-128s signature on a
transaction digest with a **199-byte program**. It processes WOTS+
chains in batches. The program includes both loops, all operands, and a
32-byte commitment to the public key and context. The input has an
**8,713-byte witness** at depth one without an annex. The stack Script
prototype uses a 625-byte program with two new hash instructions, or 387
bytes with a third instruction for reading bits.
[Signed prototype spend](../demo/vectors/studies/register_fips205_spend.json) ·
[Stack Script comparison](compact-fips205.md)

The [current application draft](../slh-dsa-sha2-128s-script.md) runs
one `CHAIN` per WOTS+ digit in a **157-byte program**. The program
embeds the key and the witness stream contains only the signature.
The depth-one witness takes 8,052 bytes. The table below breaks down
the earlier batched prototype.

| Serialized witness component | Bytes |
| --- | ---: |
| FIPS signature, in 491 sixteen-byte pieces | 7,856 |
| CompactSize lengths of the signature pieces | 491 |
| Committed key and context fields, with item length | 129 |
| Program, with item length | 200 |
| Depth-one control block, with item length | 34 |
| Witness item count | 3 |
| **Total** | **8,713** |

## Why the program gets smaller

In the register program a hash instruction can name its prefix and
input values directly. The current tree address, index, digest and root
each occupy a register. FORS uses one counted loop over 14 trees. The
hypertree uses another over seven layers. The verifier reads signature
elements sequentially and reuses the constant seed and header in every
layer. The 128-byte witness field is `PK.seed || zero48 || PK || Pure-prefix`.
The program checks its SHA256 digest against the committed literal, uses
the seed in each addressed hash, and extracts the public root for its
final comparison. The control path only authenticates the selected leaf.
[Program](../demo/register_fips205.py)

The program supplies the WOTS radix width and checksum width, the FORS
and XMSS heights, the address types, the number of trees and layers,
and the output length of each hash. It extracts message digits, sums
their distances from 15 and extracts the three checksum digits in
separate instructions. It then constructs the WOTS public key from
the chain endpoints and passes it to the binary path operation. The
two indexed hash operations also serve the compact Script interpreter.
The final check compares the computed root with the key's public root.
[FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf)

## Instruction set and bounds

| Instruction families | Purpose in the verifier |
| --- | --- |
| `READ`, `SIGHASH`, `VERIFY_EQUAL` | Read exact-size witness items, get the transaction digest and check equality with a register or literal |
| `SLICE`, `JOIN_BITS`, `DIGITS`, `SUM_ABS` | Extract fields and fixed-width digits, join integer fields, compute the sum of unsigned distances from a supplied value |
| `JOIN`, `REPEAT` | Concatenate selected bytes and execute a length-delimited body a fixed number of times |
| `HASH`, `CHAINS`, `PATH` | Hash selected segments, advance independently indexed chains, and fold ordered binary authentication paths |

Each instruction starts with a four-bit operation and a four-bit
destination register. Source operands can name registers, small byte
literals, short runs of zeros, or the innermost loop ordinal. All
16 registers start empty. `JOIN` exposes up to 520 concatenated bytes to
subsequent instructions. `HASH` can hash up to 64 segments totaling
1,024 bytes. Loops nest to four levels, each with a maximum of 255
iterations and a 255-byte body. Each dispatch spends budget, including
each iteration's instructions, and indexed hash operations debit their
full hash work before computing results. Successful completion requires
all equality checks to pass and all witness arguments to be consumed.
The model commits to the program bytes under experimental leaf version
`0xd2` in the P2MR output and transaction sighash. [Interpreter](../demo/register_vm.py)

## Work on the signed input

The [packed witness experiment](witness-stream-and-locals.md) also
runs this 199-byte program against a sequential byte stream and compares
its funded and unpadded witnesses with the original item-based reads.

The program has 33 encoded instructions. It dispatches 151 on the
signed vector, including seven batched chain instructions and 21 binary
path instructions. The FIPS computation performs 2,025 hashes and 4,116
SHA256 compression blocks, including 1,770 WOTS+ chain rounds. The
register program also hashes the 128-byte metadata field. A small
dispatch count therefore still represents thousands of hash compressions.

The illustrative register tariff charges `2367 + 3 * WOTS_rounds`
units for this program. The fixed signature costs 7,677 units against
a budget of `50 + 8713`. Across seven layers the WOTS+ checksum gives
an upper bound of 3,570 rounds, for a maximum debit of 13,077 units.
A signer can choose a 4,311-byte annex before signing to fund that
bound, bringing the serialized witness to 13,027 bytes. These figures
measure the model. Choosing a consensus tariff requires worst-case
block benchmarks.

The signed tests use a separate P2MR transaction for this leaf, replay
the FIPS signature, change individual signature parts, and check that
changing the transaction, annex or control path invalidates authorization.
[Signed tests](../demo/test_register_fips205.py)
