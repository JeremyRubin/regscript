# Yukon signature comparisons on the flat register leaf

These measurements use the [flat register leaf](historical-profiles.md).
The signed programs and work schedules differ from the
[application draft](../yukon-register-signatures.md#test-vectors).
Use the draft's vectors for the proposed leaf.

## Digit-sum projections

Choosing the most probable upper digit sum reduces the expected search
without changing the geometry or four-byte upper counters. For positive
integer radix `b`, lane count `n` and sum `s`, the mean counter search is
`b^n / [x^s](1+x+…+x^(b−1))^n`. Lowering the sum by one adds one chain
round per upper layer. The projections below use the [flat-leaf comparison
fixtures](#flat-leaf-comparison-fixtures) and their charge of one unit per
round. The budget column uses `571 + W` units for `W` witness bytes.
The replay tools report the allowance under their own tariff.

| Profile | Upper sum, published → projected | Mean upper trials, published → projected | Projected work / budget | Witness B |
| --- | ---: | ---: | ---: | ---: |
| Compact WCT, radix 64 | 1,096 → 693 | 29,054,291 → 219 | 2,739 / 3,349 | 2,778 |
| WCT5 | 620 → 403 | 10,404,726 → 119 | 3,130 / 3,922 | 3,351 |
| FORS | 1,064 → 693 | 3,922,134 → 219 | 4,557 / 5,116 | 4,545 |

The signatures commit to the programs, so using any projected sum
requires dedicated keys and newly signed inputs.

Under the same comparison model, the guarded graph's 3,510-byte
natural witness funds 4,081 units. Of the fixture's
5,002-unit charge, 3,714 are independent of the upper sum. A budget of
367 units for upper rounds permits 364 rounds across four equal layers.
This requires a sum of at least 1,295 per layer, costing about 1.9 × 10¹⁷ expected counter
trials per layer. With the four-byte counters, even one such opening
is exceedingly unlikely to be available.

## Scalar-interpreter benchmarks

The comparison target is the [2,844-byte Yukon entry](../yukon-register-signatures.md#what-an-exact-port-costs).

Two scalar-interpreter benchmarks isolate the costs of preserving the
competition entry's hash recurrence and digit encoding. The work figures
use the benchmark interpreter's tariff.

* **Hash-chain projection.** The original chain keeps the low 123 bits
  and a base-35 digit derived from the high 128 bits of *each* digest.
  The next 64-byte request places those fields at separate offsets.
  Running a full 17-step chain from the signed trace took 164 bytes of
  register code, 989 instruction dispatches and 1,693 work units,
  including setup and endpoint checking. Ordinary `CHAIN` on 17
  truncated-hash steps took 45 units for the same 34 SHA-256 blocks.
  It computes a different endpoint. This recurring cost motivated the
  16-byte truncation in the register templates. [Executable comparison](../demo/yukon_register_kernel.py)
* **Wire packing.** The 2,844-byte entry packs 177 radix-35 digits and a 210-bit
  header into 140 bytes. Encoding each digit in six bits expands the
  tail to 159 bytes, bringing that signature representation to 2,863
  bytes. The conversion is reversible. A 107-byte register component
  decodes it, including rejecting digits above 34, in 621 work units.
  This removes the large integer division from the wire decoder.
  The remaining hash recurrence and WOTS rank checks still need a full
  Register Script implementation for the original construction.
  [Tail decoder and round-trip test](../demo/test_yukon_register_tail.py)

## Fast WCT benchmarks

The five-layer radix-16 prototype at revision `51bc7f6a` carried 165 upper
states, five four-byte counters and 45 Merkle siblings above the selected
forest. It used separate stream items. The 4,532-byte signature gave a
4,795-byte depth-one witness and a 4,891-byte self-transfer. Signing from
scratch took 2,292,584 SHA-256 compressions on one message.

The [five-layer radix-32 flat vector](../demo/vectors/wct_cold_sign_spend.json)
cost 6,109 units under the tariff with per-selector rounding and a separate
per-round charge. The [grouped and cold-sign profiles](../fast-wct-signatures.md)
give the signed executions and charges for the proposed leaf.

## Flat-leaf comparison fixtures

The parameter comparisons use a separate program encoding and work
schedule. Each digest and signer measurement below belongs to its
linked fixture. The FORS fixture took 17,945,144 counter trials across
four layers.

These fixtures contain the complete program, signature,
control block, spent scriptPubKey and serialized witness hash. The
transaction fixture supplies one 100,000-satoshi spent output, a
90,000-satoshi output, sequence `0xfffffffd`, version 2 and locktime
zero. All register spends use the default sighash. The WCT transactions
pay back to the spent P2MR scriptPubKey. [Transaction inputs](../demo/fips205_spend.py)

| Vector | TapSighash | SHA-256 of serialized input witness |
| --- | --- | --- |
| [Compact WCT, radix 128](../demo/vectors/wct_compact_radix128_spend.json) | `0a3e56579484837b3b33e8f0678d6e4ab3a06be6c160ae9f2f3c380ab6808154` | `31a978dc92f9be93e186467b83639197403e9b4e39b40bc425474103cefe7ab5` |
| [Compact WCT, radix 64](../demo/vectors/wct_compact_spend.json) | `fa066e286e086d81d16a4f593fe1f46690397e35fd34fa231215bb327874b45c` | `835ab20b6d90801040fef672b841e4cf594134a3bf9991b3e65415d1da74331b` |
| [WCT5](../demo/vectors/yukon_wct_spend.json) | `bd88e2286e5506d9eae388c5538edca7bd1fbb762ca439b6e4dfcf0a39399992` | `c23f86769933db08b52e6a7028b426e61af80824eacfac218869fa2855311b3f` |
| [FORS](../demo/vectors/yukon_portable_spend.json) | `1faf2618f56f0993c47d9b716135d2b753e1e8a92ab673b586a7bc04eda61b1a` | `ab9f80255d26f5524b4cf0999c120b4953b38288db45571882dfb291f3d0d384` |
| [Guarded graph](../demo/vectors/yukon_register_spend.json) | `6c910d5f2099d49af09b2ad46034828139886f60e7025bd44c57b8e0c126fca6` | `de73273e3423741a472c3a89cafa68e29affe8d247490397201a136603aeb92f` |

For WCT5 the stream carries 3,084 bytes of seed and signature. Add its
three-byte length, the one-byte item count, the 229-byte framed program and
the 34-byte framed control block to obtain 3,351 witness bytes. The
transaction has 94 stripped bytes and two SegWit marker/flag bytes. Its
weight is 3,729 WU (933 vB), and its wtxid in display order is
`184f4692e7c7a32e43bab7a205e0104020e24144a08e3d4c98728353e41a71ac`. Additional
inputs, outputs or control-path levels change the transaction size.

For radix-64 compact WCT the witness contains 2,520 signature bytes,
the three-byte stream length, the one-byte item count, the
220-byte framed program and the 34-byte framed control block, totaling
2,778 bytes. The same 94 stripped transaction bytes and two SegWit
marker/flag bytes bring the full transaction to 2,874 bytes, a weight
of 3,156 WU (789 vB). Its wtxid in display order is
`8c903b234925b1a806ce005454baf5362351beb3910e683f7bc2773b51b3bf3f`.
Relative to WCT5, the difference is 548 signature bytes, 16 seed bytes
removed from the stream and nine program bytes.
Generation took 160,903 forest salt trials and 19,169,046 and 54,323,213
upper counter trials, counting the successful candidates.

The radix-128 vector uses 33,791 forest salt trials and 94,194 and
243,110 upper trials. Its 2,682-byte witness and 96 additional bytes
produce a 2,778-byte self-transfer weighing 3,060 WU (765 vB). Its
wtxid is `efcef1a96b8600a11809167b138719667545ba009e44ce265629a17054b3c748`.

To replay the comparison fixtures offline, use the commands below.
The WCT5, FORS and guarded-graph programs accept `--generate` to
regenerate their test keys and signatures.
Compact WCT accepts `--tree-builder PATH` for fresh key and signature
generation using the native builder. [Build and regeneration instructions](../demo/README.md#regenerating-the-two-layer-wct-vector)

```sh
python3 demo/wct_compact.py
python3 demo/wct_compact.py --radix128
python3 demo/yukon_wct.py
python3 demo/yukon_portable.py
python3 demo/yukon_register.py
python3 -m unittest discover -s demo -p 'test_yukon*.py'
python3 -m unittest discover -s demo -p 'test_wct_compact.py'
```
