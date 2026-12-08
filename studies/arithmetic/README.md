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
`MUL`. Byte width is the largest actual ScriptNum operand or result for
those instructions, including both halves of a product. Stack indices
are counted separately. Dedicated operations such as `JOIN_BITS`,
`DIGITS`, `SUM_ABS`, `CHAIN`, `PATH` and the internals of
`BIP340SCHNORR` have their own operand rules. [Trace runner](profile_spends.py) · [Operand rules](../../register-script.md#encoding-and-operands)

| Signed program | ADD | SUB | LT | NUMEQUAL | MUL | Largest arithmetic encoding |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Standard SLH-DSA-SHA2-128s, both signed witnesses | 0 | 0 | 0 | 0 | 0 | — |
| WOTS-26, certified directory, SHRINCS (both paths), FORS hypertree, guarded graph | 0 | 0 | 0 | 0 | 0 | — |
| Compact WCT radix 64/128, grouped WCT, cold WCT, WCT5 (each) | 0 | 5 | 0 | 0 | 0 | 1 B |
| RING | 53 | 42 | 90 | 3 | 0 | 4 B |
| P-521 using the curve instruction | 0 | 0 | 0 | 0 | 0 | — |
| Finney-384 using field arithmetic in Script | 37,779 | 9,702 | 11,808 | 0 | 17,640 | 9 B |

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
six product columns. All intermediate arithmetic fits a four-byte
ScriptNum. The other keeps each operand in one limb and checks the full
48-bit result. Each implementation uses either `MUL` or binary
double-and-add. [Matched programs and checks](field_cost.py)

| Limb layout | Partial product | Program bytes | Executed instructions | Work units | Python VM µs |
| --- | --- | ---: | ---: | ---: | ---: |
| Three 8-bit limbs | Double-and-add | 456 | 430 | 658 | 727 |
| Three 8-bit limbs | `MUL` | 270 | 64 | 139 | 114 |
| One 24-bit limb | Double-and-add | 54 | 131 | 191 | 235 |
| One 24-bit limb | `MUL` | 39 | 12 | 26 | 26 |

At fixed width, `MUL` saves 519 units for the byte-limb program and 165
for the single-limb program. At fixed multiplication method, a wider
accumulator saves 467 units with double-and-add and 113 with `MUL`.
The measured input uses `a = b = 0xffffff`, so the fallback executes
every conditional add. The narrow program also pays for assembling and
checking more columns. Prices include executed dispatches.
All four runs use the same 2,048-byte annex for headroom. Timings are
medians of seven batches of 100 authenticated executions on CPython
3.14.2, Darwin 24.6.0 arm64. They include the structural scan and work
meter and reuse a prepared transaction context. Native tariff calibration
requires a separate implementation and measurements.

The 24-bit experiment uses only the low product half. The software
Finney-384 and P-521 verifiers use 36 and 81 full word products per
field product, respectively, including the high halves. Their historical
end-to-end transaction weights also depend on lookup proofs, carry layout
and annex funding. The P-521 named-curve spend needs 808 work units and
zero VM multiplications. [Full software verifiers](../p521.md) · [Curve instruction receipts](../../register-curves.md#reference-implementation-and-test-vectors)

## What does moving between representations cost?

The Finney compiler reads big-endian field coordinates in one- through
four-byte pieces. The published compiler reconstructs each piece in reverse order
using one `SLICE` per byte, then appended a zero sign byte. A compiler
can emit one whole-limb `SLICE`, `BYTEREV` for multi-byte limbs, and
the same `JOIN` with `00`. Both sequences produce identical bytes,
including leading magnitude zeros. The study replaces only those
compiler routines and verifies both spends with the ordinary VM.
[Compiler comparison](finney_encoding.py)

| Finney-384 conversion | Point-addition code | Work for the same G + 2G | Full program | Signed spend work | Transaction weight |
| --- | ---: | ---: | ---: | ---: | ---: |
| Individual byte slices | 2,294 B | 7,643 | 117,487 B | 379,299 | 380,130 WU |
| Whole-limb slice and byte reversal | 1,875 B | 6,192 | 96,956 B | 308,197 | 309,029 WU |

The addition compares identical coordinates and proof bytes. Each full
spend uses the same key, 16-bit lookup windows and current annex funding
rule. Changing the program changes the TapLeaf and signed digest, so
each variant signs its own transaction. The 380,654-WU reference
spend was signed with an annex sized under the previous starting
allowance. [Historical receipt](../finney384.md#replay)

## Representation and deployment choices

**Keep the existing encodings.** Numeric instructions can consume
nonminimal ScriptNums and emit minimal ones. After reversing a field
of up to seven bytes, appending `00` makes it a nonnegative ScriptNum.
For a full eight-byte field at or above $2^{63}$ this would exceed the
signed range. For the low word representing $-2$, arithmetic emits
`82`. A protocol expecting the exact eight-byte word needs
`ff ff ff ff ff ff ff fe`.
[Arithmetic specification](../../register-script.md#policy-instructions)

**Add explicit conversions if applications need the boundary often.**
A consistent pair would decode zero through eight big-endian bytes,
zero-extend them to 64 bits, and return the minimal ScriptNum for the
signed representative of that bit pattern. Its inverse would accept a
bounded ScriptNum and return its residue as exactly eight big-endian
bytes. Thus a one-byte field `80` decodes to ScriptNum `80 00`
(+128), and the eight-byte field `80 00 00 00 00 00 00 00` decodes
to the nine-byte ScriptNum for $-2^{63}$. Encoding either positive or
negative zero yields eight zero bytes. A narrower output field still
requires a range check before truncation. The earlier one-way `WORD`
trial saved five units in the measured RING spend and 204 in a Yukon
endpoint calculation. Those trial prices and programs are documented
separately. [Conversion experiments](../finney-carries.md#which-general-instructions-help)

**Make machine words canonical.** Fixed eight-byte big-endian results
would compose directly with bit operations. The change would also
affect any byte comparison, hash or branch consuming a numeric result.
For example, RING commits to `01` for index one and to the empty string
for zero. Using eight bytes instead would produce different roots and
public keys unless the verifier explicitly re-encodes these indices.
A design using fixed words must specify how small literals, stack
indices, boolean results, the exact `IF` condition and minimal timelock
amounts cross that boundary. [RING signing algorithm](../../layered-ring-signatures.md#specification) · [Policy encodings](../../register-script.md#policy-instructions)

For a PQ-focused deployment, the 199-byte FIPS program supplies no
reason to require a general multiplier. The strongest measured case
for it is software multiword arithmetic. Keep the current encodings in
the draft, use whole-limb reversal as the baseline for future conversion
experiments, and evaluate inclusion and pricing of the full product on
its own merits before activation. The profiled hash-based programs
could execute with the multiplier unassigned. Any
template that contains `MUL` would have to wait for its activation,
because unassigned policy operations are whole-leaf success markers.

## Reproduce

From the repository root, run the signed replays, matched limb products
and signed Finney compiler comparison. All three run offline.

```sh
python3 -B bip-pq-suite/studies/arithmetic/profile_spends.py
python3 -B bip-pq-suite/studies/arithmetic/field_cost.py --time
python3 -B bip-pq-suite/studies/arithmetic/finney_encoding.py
```
