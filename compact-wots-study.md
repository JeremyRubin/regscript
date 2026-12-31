# Winternitz parameter comparisons in Register Script

Saving another 64 bytes on a one-time witness takes about **789 million
randomizer trials** on average for the 22-chain base-64 profile (`0x0e`).
The 26-chain draft averages about 10,408 trials for its **577-byte**
witness at depth one. It looks for base-32 challenge digits summing to
543 and verifies in 263 chain steps. The smaller profile uses 245 steps.
[One-time draft](one-time-wots.md) · [Base-64 vector](demo/vectors/deque/wots-0e.json)

The 27-chain example uses 583 witness bytes and omits zero digits at the
end of the signed challenge. Each profile stores its 16-byte chain
endpoints in one memory region. Profile `0x08` declares 695 compute units in a
two-byte field. [27-chain vector](demo/vectors/deque/wots-27.json)

Run `python3 demo/compact_wots.py` for the current draft profile. The remaining current comparisons replay with:

```sh
python3 demo/deque_signatures.py wots-04 wots-05 wots-08 wots-0c wots-0e wots-27 wots-28 wots-29
```

| Proposed leaf | Program B | Depth-one witness B, no annex | Executed ticks | Signed vector |
| --- | ---: | ---: | ---: | --- |
| Profile `0x04` | 90 | 673 | 679 | [Vector](demo/vectors/deque/wots-04.json) |
| Profile `0x05` | 90 | 577 | 700 | [Vector](demo/vectors/deque/wots-05.json) |
| Profile `0x08` | 88 | 415 | 2,757 | [Vector](demo/vectors/deque/wots-08.json) |
| Profile `0x0c` | 90 | 673 | 556 | [Vector](demo/vectors/deque/wots-0c.json) |
| Profile `0x0d` | 90 | 577 | 647 | [Vector](demo/vectors/compact_wots_deque_spend.json) |
| Profile `0x0e` | 90 | 513 | 588 | [Vector](demo/vectors/deque/wots-0e.json) |
| 27 chains | 80 | 583 | 485 | [Vector](demo/vectors/deque/wots-27.json) |
| 28 chains | 80 | 599 | 497 | [Vector](demo/vectors/deque/wots-28.json) |
| 29 chains | 85 | 620 | 515 | [Vector](demo/vectors/deque/wots-29.json) |

The comparative study below retains its flat-leaf byte listings, signed spends and original pricing assumptions. The historical 516-byte and 582-byte results use that encoding. [Archived signed comparisons](demo/vectors/compact_wots_spends.json)

## Omitting zero digits

The smallest signed zero-suffix witness is **582 bytes**. Its signer searches for a
randomizer that makes the last five hexadecimal digits of a 128-bit
challenge zero. The remaining 27 digits sum to 276. Script reads just
27 chain states, then advances them a total of `27 × 15 − 276 = 129`
steps. Kudinov and Nick describe omitting zero chains in WOTS+C. Here the
costs include executing the verifier as Script and paying for its work
from the serialized input witness. [Hash-based Signature Schemes for Bitcoin, §5](https://eprint.iacr.org/2025/2203)

| Signed one-time spend | Mean randomizer trials | Signature B | Script B | Chain rounds | VM work | Funded witness B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Draft profile, 26 radix-32 chains and sum 543](one-time-wots.md) | 10,408 | 432 | 93 | 263 | 592 | **580** |
| [29 chains, sum 295](demo/vectors/golf_wots_spend.json) | 35,871,785 | 480 | 85 | 140 | 493 | 620 |
| [28 chains, sum 288](demo/vectors/golf_wots_28_spend.json) | 728,170,694 | 464 | 79 | 132 | 481 | 598 |
| [27 chains, sum 276](demo/vectors/golf_wots_27_spend.json) | 7,487,100,119 | 448 | 79 | 129 | 470 | 582 |

Every row uses a 33-byte depth-one control block and needs no annex.
For the last row, the witness contains 448 signature bytes, a 16-byte
public seed, 79 Script bytes, the control block, and six bytes of
framing. An optimized two-thread arm64 search with OpenSSL 3.6.2
produced the 27-chain vector in 70.7 seconds. The portable helper
included here measured about 80 million candidates per second on the
same host. At its measured rate the mean search times for 29, 28 and
27 chains are about 0.45, 9.1 and 93 seconds. Individual searches have
a geometric tail in the random-hash model. Replaying a stored vector
requires no search.

### Comparison with SHRINCS

The submitted SHRINCS draft specifies a 548-byte minimum stateful
signature and a 48-byte public key. It does not specify a Bitcoin
opcode. For a size comparison, a dedicated SHRINCS check could use a
50-byte leaf with one byte to push the public key, the 48-byte key
and one check opcode. This model assumes that the check fixes the
`bitcoin-tx` context. The [RegScript examples](shrincs-signatures.md)
embed the ten bytes `0008 || "bitcoin0"` in the program.
With a default sighash, one signature item and no annex, the modeled
dedicated leaf gives a **637-byte** depth-one witness. This is
a hypothetical layout, not a proposed consensus or fee rule. The
32-byte P2MR root belongs to the output scriptPubKey, not this leaf.
[Submitted SHRINCS draft](https://github.com/bitcoin/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#overview)

| Serialized field | SHRINCS at depth one | 27-chain zero-suffix spend | 26-chain draft spend |
| --- | ---: | ---: | ---: |
| Encoded witness item count (bytes) | 1 | 1 | 1 |
| Signature and public data, with item lengths | 551 | 467 | 451 |
| Leaf Script, with length | 51 | 80 | 94 |
| Control block, with length | 34 | 34 | 34 |
| Total bytes | **637** | **582** | **580** |

The historical 26-chain example saves **57 witness bytes** on the first
stateful spend in this comparison.
SHRINCS also supports many stateful authorizations under one key and
has a stateless fallback inside the same signature algorithm. Under
the proposed restoration of executable depth-zero P2MR leaves, that
modeled SHRINCS leaf could use a one-byte control block, yielding
**605 bytes**, or **25 bytes more** than the draft depth-one spend. Our output
has one compact signing opportunity and a separate standard FIPS leaf.
The current FIPS fallback uses an 8,062-byte witness at depth one. It
funds every valid round count without an annex.
With the same depth-one layout and no annex, the 5,777-byte stateless
SHRINCS signature would occupy a 5,866-byte input witness. Both SHRINCS
witness sizes are calculated from the modeled native leaf. Its stateless
parameter set has a signing budget of `2^40` signatures per key. The
standard FIPS profile's claim covers up to `2^64`.
[Depth-zero proposal](https://github.com/bitcoin/bips/pull/2388) ·
[P2MR hybrid policy](p2mr-hybrid-signatures.md) ·
[SHRINCS state and backup](https://github.com/SHRINCS/shrincs-bip/blob/0dc3bf328c2e20527e726a8b09f76b4613740c7e/SHRINCS.md#overview)

### Signing and verification

Let `P` be a fresh 16-byte public seed and `V[i,0]` an independent
16-byte secret for each of the `L` lanes. Write `H` for SHA-256.
The signer fixes the complete transaction digest before choosing its
private randomizer. It reserves the key for one signing operation
under the [key retirement rules](one-time-wots.md#key-retirement).

```text
V[i,j+1] = first_16_bytes(H(P || u8(i) || u8(j) || V[i,j]))
E[i]     = V[i,15]
D        = first_16_bytes(H(TapSighash32 || R16))
sig      = R16 || V[0,d[0]] || ... || V[L-1,d[L-1]]
```

Read `D` as 32 consecutive big-endian nibbles. The signer requires
the last `32 − L` digits to be zero and the sum of all digits to equal
the profile's target `S`. It releases only the accepted randomizer and
states. The public seed and chain states have the same widths as in the
earlier compact profiles. The chain-step preimage is 34 bytes, the
challenge preimage is 48 bytes, and the key commitment has its own
fixed length for each profile. These lengths separate the three hash
uses. The full TapSighash commits to the exact leaf and spending policy.

For 29 lanes the key commitment is
`Q = H(P || BE2(S) || 0x0000 || E[0] || ... || E[28])`. Script substitutes
the actual sum of the first 29 digits and the zero-extended 12-bit
suffix for the two 16-bit fields. Its final 32-byte equality checks
the endpoints, sum and suffix together. For 27 and 28 lanes the key
commitment is `Q = H(P || BE2(S) || E[0] || ... || E[L-1])`. Script
uses the sum of **all 32 digits** and reads chain states only for the
first `L`. The signer must still grind the suffix to zero.

To see why the latter check suffices against advancing an honest
signature, consider a different accepted challenge with the same sum.
Every omitted digit of the signed challenge was zero. If every
disclosed digit stays the same or increases, the total can stay equal
only if every digit, including every omitted digit, stays unchanged.
A different accepted challenge therefore needs an earlier state on
some disclosed chain or a break of the hash bindings. This argument
depends on the honest signer choosing a zero suffix. The verifier also
accepts nonzero suffixes. A suffix with sum `t` adds `t` rounds and
`t` work units to the zero-suffix cost. For 27 chains, the maximum is
`470 + 5 × 15 = 545` units, within the bare witness allowance of 1,153.
For 28 chains, the maximum is `481 + 4 × 15 = 541` units, within the
bare allowance of 1,169. Both bounds include every accepted suffix.
Tests exercise nonzero suffixes with and without a signed annex. [Boundary tests](demo/test_golf_wots.py)

The exact expected search count is `2^128 / [x^R](1+x+...+x^15)^L`,
where `R = 15L − S`. The revised tariff also permits signing closer to
the central sums. For the existing 27-, 28- and 29-lane layouts, sums
203, 210 and 218 would fund every accepted suffix in the same bare
witnesses and require about 63.3 million, 4.03 million and 256,266
trials respectively. These are coefficient and funding calculations.
The signed vectors retain their original sums. Their
scripts establish expressibility and funded validation. A concrete
multi-key and quantum security analysis of these particular parameters,
hash domains and signing rules remains open.

### Exact 27-chain Script

The first 47 bytes are shared by every key in this profile. The final
32 bytes are the signed vector's public commitment. The body of the
27-iteration loop occupies 15 bytes.

```text
00 10 01 10 d2 00             # READ seed, READ randomizer, SIGHASH DEFAULT
13 10 02 02 01                # HASH sighash || randomizer, keep 16 bytes
94 03 00 04 20                # DIGITS: 32 big-endian nibbles
a5 04 00 02                   # SUM_ABS: two-byte sum of all 32 digits
50 1b 0f                      # REPEAT 27
36 c4 00 01 01                #   SLICE one digit by iteration
07 10                         #   READ one 16-byte state
ef 07 06 0f 0f 02 00 30       #   CHAIN to position 15, push endpoint
17 20 03 00 05 9a             # HASH seed || sum || 27 ordered endpoints
c7 ff 20                      # VERIFY_EQUAL against the following 32 bytes
0b 87 2a 43 6a db 72 85 8f 78 10 2b ad 63 07 bf
9d 64 33 68 bb 47 61 b4 75 f5 68 89 22 86 33 50
```

## Signed results

Among the original four profiles the smallest witness required at depth
one is **580 bytes**, for radix 32. The two radix-16 profiles each fit
their natural 676-byte witness. Sum 335 uses 145 verification rounds
and about 59,133 randomizer trials on average. The central sum of 240
uses 240 rounds and about 66 trials.

| Profile ID | Radix | Chains | Digit sum | Mean signing trials | Signature B | Script B | Chain rounds | Work units | Witness B before annex | Minimum funded B | Recorded witness B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `0x0d` (draft) | 32 | 26 | 543 | 10,408 | 432 | 93 | 263 | 592 | 580 | **580** | 580 |
| `0x0e` (size study) | 64 | 22 | 1,141 | 788,856,872 | 368 | 93 | 245 | 533 | 516 | **516** | 516 |
| `0x0c` | 16 | 32 | 335 | 59,133 | 528 | 93 | 145 | 538 | 676 | 676 | 676 |
| `0x04` | 16 | 32 | 240 | 66 | 528 | 93 | 240 | 633 | 676 | 676 | 866 |
| `0x05` | 32 | 26 | 500 | 977 | 432 | 93 | 306 | 635 | 580 | **580** | 929 |
| `0x08` | 256 | 16 | 2,040 | 748 | 272 | 88 | 2,040 | 2,248 | 415 | 1,677 | 4,265 |

The draft profile's 580 bytes consist of 432 signature bytes, a 16-byte
public seed, 93 Script bytes, a 33-byte control block and six bytes
of witness framing.
The last column includes the annex committed by each original signature.
For a newly signed spend, profile `0x08` requires a 1,259-byte annex
plus its three-byte CompactSize length. The other five profiles fit
without padding. [Witness encoding and tariff](one-time-wots.md#witness-and-work)

The 432-byte signature gives a practical point inside the 300–500 byte
range. The 272-byte signature demonstrates how a smaller signature can
cost more block weight. For an external comparison, the original SHRINCS
proposal reported a 292-byte WOTS+C signature and a 324-byte first
stateful signature. The current SHRINCS draft gives 548 bytes for its
minimum stateful signature. Each of those figures uses the authors'
signature format. The minimum funded column includes the Bitcoin Script,
proof, witness framing and any padding required by this register tariff.
[Original SHRINCS proposal](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158) ·
[Current SHRINCS specification](https://github.com/bitcoin/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#stateful-constants)

## Construction

Let `H` denote SHA-256, `first(k, x)` the first `k` bits in big-endian
order, and `||` byte concatenation. A profile fixes its one-byte identifier
`p`, digit width `b`, number of chains `L`, and required digit sum `S`.
Generate an independent uniform 16-byte public seed `P` and `L` independent
uniform 16-byte secret chain starts. Set `m = 2^b - 1`. The domain,
profile, lane and step fields below each occupy one byte.

```text
V[i,0]   = secret[i]
V[i,j+1] = first(128, H(0x00 || p || P || i || j || V[i,j]))
E[i]     = V[i,m]
Q        = H(0x01 || p || P || E[0] || ... || E[L-1])
D        = first(b * L, H(0x02 || p || P || R || TapSighash))
```

The program commits to the 32-byte public key commitment `Q`. Select its
annex before signing. Compute the full 32-byte `SIGHASH_DEFAULT` digest
for this input, program, and annex with code separator position
`0xffffffff`. After reserving the key for this signature, draw fresh
private uniform 16-byte candidates for `R` until the `L` consecutive
big-endian digits of `D` have sum `S`. Send the accepted randomizer once.
The signature is `R || V[0,d[0]] || ... || V[L-1,d[L-1]]`. The public
seed is additional witness data. The leaf reads `P || signature` from
a single witness item. A wallet must durably retire the key
before signing. The demo's lock and in-memory reservation cover a single
process. [One-time signing requirements](one-time-wots.md#key-retirement)

The verifier computes the challenge from the actual sighash, checks
`sum(d) == S`, reads one 16-byte state per lane, advances lane `i` from
step `d[i]` to its endpoint, and checks the ordered endpoint commitment.
The three domain tags separate chain steps, key commitments, and message
hashes. The profile identifier separates parameter sets. Both the
radix-32 and radix-64 programs request 17 bytes from `HASH`. Their
`DIGITS` instructions consume the first 130 and 132 bits respectively.

## Verification and signing costs

The number of verification rounds for every valid signature is
`L * m - S`. Each step hashes 36 bytes including its two address bytes
and 16-byte state. Each step costs one SHA-256 compression block. The
scalar chain setup covers its source segments. Script dispatch, digest extraction,
the sum check and endpoint compression account for the
remaining work. The funding figures and parameter scan below used the
earlier allowance of `571 + W` for a serialized witness of `W` bytes.
A fixed round count lets the signer select the minimum funding annex
before using the one-time key.
[Current work accounting](register-script.md#work-accounting)

For the 93-byte radix-16 program, the fixed charge is 393 units. Its
676-byte witness funds 1,247 units, enough for all 480 possible
rounds. A sum of 300 would use
180 rounds and fit the same unpadded witness with about 921 expected
signing trials. These intermediate values follow from the same tariff
and counting formula.

For the radix-32 draft, the 580-byte witness funds 1,151 units. After
329 fixed units, it covers all 806 possible chain steps. The published
sum of 543 leaves 559 units of headroom. Sum 550 would leave 566 units and increase the mean
signing search to 16,778 trials. Relative to the earlier sum-335
radix-16 profile, the new draft increases key generation from 480 to
806 chain steps and signed-state derivation from 335 to 543 steps.
The randomized challenge consumes 130 bits in place of 128. The new
sum admits about `2^116.65` distinct accepted digit strings, compared
with `2^112.15` for the earlier profile. These are counts of accepted
encodings. The security considerations below describe the additional
assumptions required to turn them into a forgery bound.

The signed radix-64 study uses 22 chains, a 132-bit challenge and sum
1,141. Key generation takes 1,386 chain steps. Verification uses
`22 × 63 − 1,141 = 245` steps, in addition to 288 fixed units. Its
516-byte witness supplies 1,087 units and the verifier uses 533. The
profile saves another 64 witness bytes and admits about `2^102.44`
digit strings. The search probability
is the coefficient of degree 1,141 in `(1 + x + … + x^63)^22` divided
by `2^132`.

For the published spend, three CPU threads on an Apple M4 drew private
randomizers using OpenSSL 3.6.2, hashed the 66-byte challenge preimage
and checked all 22 digits. One search processed 334,675,652 candidates
in 7.709 seconds, about 43.4 million per second across the workers.
At that throughput the expected search is about 18.2 seconds. The
published duration is one draw from the signing distribution. The
timing covers the native randomizer search. Python independently checked
the selected digits and verified the signature on its transaction.

The following parameter scan uses at least 128 challenge bits and the
minimum number of full-width digits for each radix. For each geometry
it chooses the most probable sum whose fixed round count fits the
natural, unpadded depth-one witness. It uses the same register compiler,
including the byte-aligned shortcut for radix 256. Expected searches
are calculated. The radix-32 and radix-64 signed vectors above use
sums 543 and 1,141 respectively.

| Digit width | Chains | Natural witness B | Fixed work | Selected sum | Mean randomizer trials |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 43 | 852 | 508 | 150 | 38 |
| 4 | 32 | 676 | 393 | 240 | 66 |
| 5 | 26 | 580 | 329 | 403 | 119 |
| 6 | 22 | 516 | 288 | 693 | 219 |
| 7 | 19 | 468 | 256 | 1,630 | 13,150 |
| 8 | 16 | 415 | 208 | 3,302 | 17.2 million |

Assuming independent uniform hash outputs, the probability of accepting
a randomizer is `[x^S](1 + x + ... + x^m)^L / 2^(b * L)`, where
`[x^S]` selects the coefficient of degree `S`. Its reciprocal is the
mean number of signing trials, including the successful trial. These
are expected hash counts. Individual signers can take longer.

## Security considerations

Any two distinct digit strings with the same sum differ in at least one
position where the second digit is smaller. Advancing the disclosed chain
states alone therefore cannot sign a different accepted digit string.
A changed transaction might instead give the same digit string with a
different randomizer. A signer draws the randomizer privately after it
receives the full digest so that a requester cannot choose a colliding
message pair for a known public truncation before making its signing
request. The verifier accepts any randomizer satisfying the prescribed
check. No chain state from a rejected trial is released.

The fixed-sum argument covers only the ordering of chain positions.
Security also depends on the randomized challenge, the addressed and
truncated chain function, the ordered endpoint commitment, the transaction
digest, and one-time key use. Choosing an off-center sum reduces the
number of accepted digit strings and increases signing work. The published
WOTS+C analysis motivates the construction. These particular hash domains,
parameter choices and their concrete multi-key and quantum forgery bounds
would need separate analysis for a Category 1 claim. The standardized
SLH-DSA verifier is available as an independently authorized sibling leaf.
[SPHINCS+C, §3 and Appendix B](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf) ·
[Two-branch P2MR policy](p2mr-hybrid-signatures.md)

## Historical replay

Run these commands from the repository root.

```sh
python3 demo/compact_wots.py --study
python3 demo/golf_wots.py
python3 -m unittest discover -s demo -p 'test_compact_wots.py'
python3 -m unittest discover -s demo -p 'test_golf_wots.py'
python3 -m unittest discover -s demo -p 'test_p2mr_hybrid_signatures.py'
```

Replay reconstructs the funded transaction and every program byte,
independently verifies the signature, authenticates the P2MR leaf, executes
the program, and checks the serialized witness hash. Entry `"14"` of
`compact_wots_spends.json` records the radix-64 public seed, signature
and transaction data. The first 16 signature bytes are the accepted
randomizer `fa2d24385558a23560ae5397f53981d5`. Replay uses those bytes
directly. A fresh signing run samples a new one-time key and produces a
different witness. The following invocation, from `demo`,
uses the slower pure-Python search and retains the same public recovery
sibling. The one-time secret starts of the published spend are private.

```python
from compact_wots import make_vector, replay
from fixtures import load_vector

published = load_vector("compact_wots_spends.json")["14"]
fresh = make_vector(14, bytes.fromhex(published["sibling_hex"]))
print(replay(fresh))
```

To generate a fresh 28-chain spend with two CPU threads, build the
optional helper using a C11 compiler, POSIX threads and OpenSSL
libcrypto. These commands print a new signed vector and leave the
recorded vectors available for replay.

```sh
cc -O3 -std=c11 -pthread demo/wots_nonce_search.c \
  $(pkg-config --cflags --libs libcrypto) -o /tmp/wots_nonce_search
python3 demo/golf_wots.py --sign 28 --nonce-search /tmp/wots_nonce_search
```

The Python signer chooses a fresh private 128-bit starting value after
fixing the transaction digest and retiring the one-time key. The helper
searches its two disjoint counter ranges and returns only a candidate
randomizer. Python rechecks its length, zero suffix and digit sum before
using any secret chain states. Without the helper, `--sign` uses
independently sampled randomizers in Python. [Signer and compiler](demo/golf_wots.py) ·
[Native nonce search](demo/wots_nonce_search.c)
