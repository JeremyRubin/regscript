# Arithmetic in Register Script

The 199-byte FIPS 205 verifier consumes unsigned fields directly. Its
54-bit tree index passes from `SLICE` to the address and hash instructions.
It never goes through policy arithmetic. Software field multiplication
has different requirements. The Finney-384 verifier propagates both halves
of a 64-bit product and repeatedly converts encoded coordinates into
numeric limbs. These are separate reasons to evaluate field widths,
general arithmetic width and the `MUL` instruction. [FIPS assembler](../../demo/register_fips205.py) · [Finney multiplier](../../demo/finney_mul.py)

## Which signed programs use arithmetic?

These counts come from executing signed spends under the draft VM.
The arithmetic columns cover `ADD`, `SUB`, `LT`, `NUMEQUAL` and
`MUL`. Byte width is the size of a numerical operand or result, including both
halves of a product. Predicates return a canonical byte-string boolean. Stack indices
are counted separately. Dedicated operations such as `JOIN_BITS`,
`DIGITS`, `SUM_ABS`, `CHAIN`, `PATH` and the internals of
`BIP340SCHNORR` have their own operand rules. [Trace runner](profile_spends.py) · [Operand rules](../../register-script.md#encoding-and-operands)

| Signed program | ADD | SUB | LT | NUMEQUAL | MUL | Largest arithmetic encoding |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Standard SLH-DSA-SHA2-128s, both signed witnesses | 0 | 0 | 0 | 0 | 0 | — |
| WOTS-26, certified directory, SHRINCS (both paths), FORS hypertree, guarded graph | 0 | 0 | 0 | 0 | 0 | — |
| Compact WCT radix 64/128, grouped WCT, cold WCT, WCT5 (each) | 0 | 5 | 0 | 0 | 0 | 8 B |
| RING | 51 | 40 | 46 | 2 | 0 | 8 B |
| P-521 using the curve instruction | 0 | 0 | 0 | 0 | 0 | — |
| Finney-384 using field arithmetic in Script | 37,485 | 9,702 | 11,772 | 0 | 17,346 | 8 B |

RING's largest arithmetic operand in this run is the retry threshold
213,526,732. Its 33-bit position stays in byte fields. Its ring index
runs modulo 16,381 and the scheme uses the **minimal ScriptNum bytes** of
that index in its chain and node hashes. The stateful SHRINCS path uses
eight indexed stack operations, with maximum index one. The trace gives
the numeric widths observed on each signed path. A separate structural
scan of all 14 hash-based fixtures found **no encoded `MUL`**, including
in unselected branches and loop bodies. In the standard FIPS program the
bytecode also establishes the absence of all five policy arithmetic
instructions for every signature. [RING preimages](../../layered-ring-signatures.md#encodings-and-keys) · [Exact FIPS program](../../slh-dsa-sha2-128s-script.md#script)

## What do width and multiplication each buy?

The matched test checks a 24-bit limb product, the operand size used by
an earlier Finney field multiplier. Every program reads the same 12 bytes
(`BE3(a) || BE3(b) || BE6(claim)`) and enforces `claim = a × b`.
One implementation splits the operands into three byte limbs and checks
six product columns. Its column sums fit in 18 bits. The other keeps each operand in one limb and checks the full
48-bit result. Each implementation uses either `MUL` or binary
double-and-add. [Matched programs and checks](field_cost.py)

| Limb layout | Partial product | Program bytes | Executed instructions | Draft work units |
| --- | --- | ---: | ---: | ---: |
| Three 8-bit limbs | Double-and-add | 432 | 424 | 638 |
| Three 8-bit limbs | `MUL` | 246 | 58 | 104 |
| One 24-bit limb | Double-and-add | 48 | 129 | 184 |
| One 24-bit limb | `MUL` | 30 | 9 | 14 |

The measured input uses `a = b = 0xffffff`, so the double-and-add
implementations execute every conditional add. The runner also verifies
the zero case, sign boundaries, and mismatches at both ends of the
48-bit claimed result. All four spends use a 2,048-byte annex for
measurement headroom. The 30-byte program reads the two operands and
the claimed result, zero-extends all three, multiplies and verifies
equality. [Matched programs and checks](field_cost.py)

## What does moving between representations cost?

The release Finney-384 compiler reads big-endian coordinates and
uses `SLICE` with an eight-byte destination to extract a limb and
zero-extend it in one instruction. A second compiler emits a slice at
the field's original width followed by `UNPACK unsigned_be` for named
destinations. Both verify the same point addition and produce signed
spends using the same key and 16-bit lookup windows. Each spend signs
its own program commitment. [Compiler comparison](finney_encoding.py)

| Finney-384 conversion | Point-addition code | Work for G + 2G | Full program | Signed spend work | Transaction weight |
| --- | ---: | ---: | ---: | ---: | ---: |
| Eight-byte slice | 1,683 B | 5,228 | 86,427 B | 260,394 | 130,788 WU |
| Slice then unpack | 1,803 B | 5,706 | 92,307 B | 283,816 | 136,668 WU |

RING crosses a different boundary. Its hash preimages contain minimal
signed-magnitude indices, so the verifier uses `PACK scriptnum` on the
eight-byte word at that boundary. Stwo reads four-byte little-endian
field elements with `LOAD32`. Neither workload needs a variable-width
arithmetic result. [RING encoding](../../layered-ring-signatures.md#encodings-and-keys) ·
[Stwo word compiler](../stark/routines/release.md)

The previous revision's ScriptNum operand widths, per-byte Finney
lowering and signed receipts are reproducible from the complete tree
at `e93dc658776461b385918cf1ee5e535a7bd10746`.
[Earlier arithmetic study](https://github.com/jeremyrubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/studies/arithmetic/README.md)

## Reproduce

From the repository root, run the signed replays, matched limb products
and signed Finney compiler comparison. All three run offline.

```sh
python3 -B studies/arithmetic/profile_spends.py
python3 -B studies/arithmetic/field_cost.py --time
python3 -B studies/arithmetic/finney_encoding.py
```
