# RegScript vs. Great Script Restoration

The stateful SHRINCS spend needs a 193-byte program in Register Script
and 336 bytes in Great Script Restoration (GSR). RegScript transmits
659 of the 660 signature bytes because the spending leaf fixes the
first byte. RegScript advances hash chains inside a single instruction
and runs loop bodies in place. GSR uses macros that expand into stack
instructions. Sized for the same P2MR tree, the RegScript example
saves **146 weight units** on this spend.

The tradeoff goes the other way when a program needs wide arithmetic or
transaction fields. GSR can multiply two wide operands or read a field
directly. RegScript programs have to assemble those operations from
smaller steps. Both designs are proposals.
[RegScript draft][regscript] · [GSR proposal overview][gsr]

## A measured comparison with SHRINCS

Both prototypes implement SHRINCS, a hash-based signature scheme with
two spending paths. The wallet normally signs with one of 256 one-time
keys. Its fallback uses a larger signature whose key can sign again
without tracking which positions it has used.

We measured one-input, one-output transactions for both paths. Each
prototype signs its own transaction digest, so changing the payment
invalidates the signature. GSR uses its pinned SHRINCS draft. The
RegScript examples use the submitted draft, which changes the hash used
to search for a valid stateful signature. Both RegScript programs are
transmitted uncompressed. [Method and replay][comparison] · [Signed examples][shrincs]

The submitted SHRINCS draft specifies the signature algorithm and a
48-byte public key. A design with a dedicated Bitcoin opcode and a fixed
`bitcoin-tx` context could use a 50-byte script, with one push byte,
48 key bytes, and one opcode. The RegScript programs store all 48 key
bytes and 12 bytes of encoded context. The output stores the 32-byte P2MR
root. [SHRINCS draft][submitted-shrincs] ·
[Native layout model][comparison]

| Spending path | Upstream signature | GSR program | RegScript program | GSR transaction | RegScript transaction |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stateful (BXMSS-8) | 660 B | 336 B | 193 B | 1,447 WU | 1,269 WU |
| Stateless fallback | 5,777 B | 514 B | 197 B | 6,742 WU | 6,390 WU |

On either path, the RegScript witness omits the upstream signature's
one-byte indicator. The transactions save **178 weight units (12.3%)**
on the usual path and **352 (5.2%)** on fallback. Part of that
difference comes from the output type. The GSR prototype runs on
Taproot, whose control block carries a 32-byte internal key. Its
authors also envisage a keyless
Pay-to-Merkle-Root (P2MR) output. With both transactions sized for the
same two-leaf P2MR tree, the savings attributable to the program and
witness encoding are **146 and 320 weight units**. Verification speed
would take a separate benchmark on the same hardware.
[Size breakdown][comparison] · [GSR prototype][gsr-shrincs]

## Why these programs differ in size

A hash-based verifier repeats the same few operations many times. It
advances a chain of hashes, computes a root from a Merkle path, and keeps
intermediate values for the next round. In RegScript, `CHAIN` advances
the hash chain, `PATH` computes the Merkle root, and `REPEAT` stores the
loop body once in the program. The program reads the signature in
order and can keep a seed in one register while updating the hash in
another. The same design fits a standard SLH-DSA-SHA2-128s verifier in
182 bytes. Its complete witness is 8,205 bytes, including the 7,856-byte
signature. [`CHAIN`][chain] · [`PATH`][path] · [SLH-DSA verifier][fips]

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
The RegScript example pays in program and witness bytes to recover
information that GSR exposes directly.
[RegScript vault walkthrough](../web/editor/introspection.md) · [Signature rules][sighash] · [GSR proposal][gsr]

## Who pays for verification?

Each input contributes `164 + W` compute units (CU) by default, where
`W` counts bytes in the serialized witness. A RegScript program can
declare a different contribution in its header. The validator adds the
input contributions to a shared budget of four ticks per CU.
The 891-byte stateful SHRINCS witness contributes 1,055 CU and spends
1,213 ticks. The 6,012-byte fallback contributes 6,176 CU and spends
6,284 ticks. Both fit individually. [Work accounting][work] · [Signed examples][shrincs]

GSR also pools work across eligible inputs. Its proposed prices draw on
native benchmarks across 14 systems. RegScript still needs comparable
measurements to calibrate its prices. [GSR budget][budget] · [BIP 440 benchmarks][440] · [RegScript validation analysis][audit]

## Why the default starts at 164 CU

Each input carries at least 164 WU outside its witness. At one CU per WU
for those bytes and its witness, a block consisting entirely of defaults
fits the four-million-CU cap whenever it fits Bitcoin's block weight
limit. With declarations, validators check both totals. A compute-heavy
spend can declare more in its program. The P-521 example declares 763 CU.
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
