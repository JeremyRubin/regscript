# RegScript vs. Great Script Restoration

The stateful SHRINCS spend needs a 181-byte program in Register Script
and 336 bytes in Great Script Restoration (GSR). RegScript transmits
659 of the 660 signature bytes because the spending leaf fixes the
first byte. RegScript advances hash chains inside a single instruction
and runs loop bodies in place. GSR uses macros that expand into stack
instructions. Sized for the same P2MR tree, the RegScript example
saves **158 weight units** on this spend.

GSR can multiply two wide operands. A RegScript program has to split
them into 64-bit words and manage the carries. Both designs can read
transaction fields directly and both are proposals.
[RegScript draft][regscript] · [GSR proposal overview][gsr]

## A measured comparison with SHRINCS

Both prototypes implement SHRINCS, a hash-based signature scheme with
two spending paths. The wallet normally signs with one of 256 one-time
keys. Its fallback uses a larger signature whose key can sign again
without tracking which positions it has used.

We measured one-input, one-output transactions for both paths. Each
prototype signs its own transaction digest, so changing the payment
invalidates the signature. GSR uses its pinned SHRINCS draft and the
`bitcoin-tx` context. The RegScript examples use draft 0.2.0, which
changes the hash used to search for a valid stateful signature, and
the eight ASCII bytes `bitcoin0` as the signing context. Both RegScript
witnesses carry the raw program. [Method and replay][comparison] ·
[Signed examples][shrincs]

The submitted SHRINCS draft specifies the signature algorithm and a
48-byte public key. A dedicated Bitcoin opcode with a fixed context
could use a 50-byte script, with one push byte, 48 key bytes and one
opcode. The RegScript programs store all 48 key bytes and the ten
bytes `0008 || "bitcoin0"`. The output stores the 32-byte P2MR root.
[SHRINCS draft][submitted-shrincs] · [Native layout model][comparison]

| Spending path | Upstream signature | GSR program | RegScript program | GSR transaction | RegScript transaction |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stateful (BXMSS-8) | 660 B | 336 B | 181 B | 1,447 WU | 1,257 WU |
| Stateless fallback | 5,777 B | 514 B | 183 B | 6,742 WU | 6,376 WU |

On either path, the RegScript witness omits the upstream signature's
one-byte indicator. The transactions save **190 weight units (13.1%)**
on the usual path and **366 (5.4%)** on fallback. Part of that
difference comes from the output type. The GSR prototype runs on
Taproot, whose control block carries a 32-byte internal key. Its
authors also envisage a keyless
Pay-to-Merkle-Root (P2MR) output. With both transactions sized for the
same two-leaf P2MR tree, the savings attributable to the program and
witness encoding are **158 and 334 weight units**. These figures
include two bytes per path from the shorter signing context.
Verification speed would take a separate benchmark on the same
hardware.
[Size breakdown][comparison] · [GSR prototype][gsr-shrincs]

## Why these programs differ in size

A hash-based verifier repeats the same few operations many times. It
advances a chain of hashes, computes a root from a Merkle path, and keeps
intermediate values for the next round. In RegScript, `CHAIN` advances
the hash chain, `PATH` computes the Merkle root, and `REPEAT` stores the
loop body once in the program. Each `CHAIN` can read a signature element
and select its starting digit in one dispatch. The stateful program
executes 114 instructions and the stateless one executes 284. The same
design fits a standard SLH-DSA-SHA2-128s verifier in 157 bytes. Its
depth-one witness is 8,052 bytes, including the 7,856-byte signature.
[`CHAIN`][chain] · [`PATH`][path] · [SLH-DSA verifier][fips]

GSR lets an author define a sequence of stack operations once and call it
from several places. On the two SHRINCS paths, 336 and 514 committed
program bytes expand to 8,279 and 38,462 bytes. Witness weight counts the
short encoded programs. The verifier charges to expand them, including
branches the spend never takes. RegScript loops run the same body in
place, and several parts of the program can call one routine. Its verifier
charges to scan the program and run the instructions the spend uses.
[Macro expansion measurements][comparison]

## What else can the language express?

A Falcon verifier needs a polynomial product. The GSR prototype computes
one with a single multiplication of two 2,560-byte operands. A RegScript
value holds up to 520 bytes, and arithmetic operates on 64-bit words. To
do wide arithmetic there, an author has to split the operands and manage
the carries. [Falcon prototype][falcon] · [Restored opcodes][441] · [RegScript limits][regscript]

A vault has a different need. It must check where the money goes next.
GSR’s `OP_TX` lets a script read a transaction field directly. In the
current RegScript vault, the witness supplies the necessary fields. The
script constructs the outputs it permits, rebuilds the transaction digest,
and checks it against `SIGHASH`. Both designs can enforce the destination.
The RegScript example pays in program and witness bytes for this
reconstruction. A vault using `TXGET` can read the spent amount and
the output fields directly.
[RegScript vault walkthrough](../web/editor/introspection.md) · [Signature rules][sighash] · [GSR proposal][gsr]

## Who pays for verification?

Each RegScript input gets `164 + W` compute units (CU) by default, where
`W` counts bytes in the serialized witness. A RegScript program can
declare an absolute allowance in its header. Each CU buys four ticks
for that input alone.
The 879-byte stateful SHRINCS witness contributes 1,043 CU and spends
1,052 ticks. The 5,998-byte fallback contributes 6,162 CU and spends
5,591 ticks. Both fit individually. [Work accounting][work] · [Signed examples][shrincs]

GSR pools work across eligible inputs. Its proposed prices draw on
native benchmarks across 14 systems. RegScript still needs comparable
measurements to calibrate its prices. [GSR budget][budget] · [BIP 440 benchmarks][440] · [RegScript validation analysis][audit]

## Why the default starts at 164 CU

Each native input carries 164 WU outside its witness. A default
allowance fits within that input’s weight. A higher declaration adds
the excess to block weight, while a lower declaration earns no discount.
The example using the initial P-521 curve declares 762 CU.
[Curve pricing][curves] · [Block-wide work bound][block-work]

[regscript]: ../register-script.md
[chain]: ../register-script.md#op-chain
[path]: ../register-script.md#op-path
[work]: ../register-script.md#work-accounting
[curves]: ../register-curves.md#registry-and-work
[p521]: ../studies/custom-curve/README.md#signed-spends
[block-work]: ../register-script.md#work-accounting
[sighash]: ../register-script.md#transaction-signatures
[fips]: ../slh-dsa-sha2-128s-script.md
[comparison]: ../studies/gsr.md
[audit]: ../validation-dos-audit.md
[shrincs]: ../shrincs-signatures.md
[submitted-shrincs]: https://github.com/bitcoin/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md
[gsr]: https://mirror.b10c.me/lists/bitcoindev/34b14b4f-7dce-466e-9d80-1af3b465c40fn@googlegroups.com/
[440]: https://github.com/bitcoin/bips/blob/503939b53d032d8d623eb3367cb0aae68c481947/bip-0440.mediawiki
[441]: https://github.com/bitcoin/bips/blob/3a13d60ff202b94b9e02e7c58d6a7e87a94f3899/bip-0441.mediawiki
[budget]: https://github.com/jmoik/bips/blob/0254e6b5728a657575c1015b79682279bb608914/bip-0440.mediawiki#design
[falcon]: https://github.com/bitcoin-gsr/falcon-gsr/blob/71dc1a8cc39a41613e4be586f8cf445b80deffdb/README.md
[gsr-shrincs]: https://github.com/bitcoin-gsr/shrincs-gsr/blob/83ec6cc7f2028736796c44b8cb67019930792ebb/README.md
