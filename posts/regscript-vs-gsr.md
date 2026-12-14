# RegScript vs. Great Script Restoration

The usual SHRINCS spend carries a 660-byte signature. To check it, the
Register Script prototype needs a 224-byte program. The Great Script
Restoration prototype needs 336 bytes. Both verify the signature. Where
does the difference come from?

Register Script gives the verifier named registers, counted loops and
instructions for hashing. Great Script Restoration (GSR) extends Bitcoin’s
existing stack language with reusable code, wider arithmetic and access
to transaction fields. Both are draft proposals. We can compare them on
signed transactions prepared for each prototype.
[RegScript draft][regscript] · [GSR proposal overview][gsr]

## A measured comparison with SHRINCS

Both prototypes implement SHRINCS, a hash-based signature scheme with
two spending paths. The wallet normally signs with one of 256
one-time keys. It can use a larger stateless signature as a fallback. We
compared one-input, one-output transactions for both paths. Each verifier
checks a signature over its own transaction digest. Changing the payment
invalidates the signature. The size comparison uses the earlier SHRINCS
draft pinned by GSR; the current RegScript signed examples use the
submitted draft, which changes the stateful grind hash without changing
these sizes. [Method and replay][comparison] · [Signed examples][shrincs]

The submitted SHRINCS BIP specifies a 48-byte public key and the
signature algorithm, but no Bitcoin opcode. A hypothetical dedicated
check with the key in its leaf would take 50 script bytes: one push,
48 key bytes and one opcode, if the check fixes the `bitcoin-tx`
context. The RegScript programs embed all 48 key bytes and 12 bytes
of encoded context. The 32-byte P2MR root lives in the output,
not in the revealed verifier leaf. [SHRINCS draft][submitted-shrincs] ·
[Native layout model][comparison]

| Spending path | Signature | GSR program | RegScript program | GSR transaction | RegScript transaction |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stateful (BXMSS-8) | 660 B | 336 B | 224 B | 1,447 WU | 1,301 WU |
| Stateless fallback | 5,777 B | 514 B | 231 B | 6,742 WU | 6,425 WU |

The RegScript transactions save **146 weight units (10.1%)** on the usual
path and **317 (4.7%)** on fallback. Part of that difference comes from
the output type. The GSR prototype runs on Taproot, whose control block
carries a 32-byte internal key. Its authors also envisage a keyless
Pay-to-Merkle-Root (P2MR) output. With both transactions sized for the
same two-leaf P2MR tree, the savings attributable to the program and
witness encoding are **114 and 285 weight units**. Verification speed
would take a separate benchmark on the same hardware.
[Size breakdown][comparison] · [GSR prototype][gsr-shrincs]

## Why these programs differ in size

A hash-based verifier repeats the same few operations many times. It
advances a chain of hashes, computes a root from a Merkle path and keeps
intermediate values for the next round. RegScript’s `CHAIN` and `PATH` instructions do the hash work, and
`REPEAT` encodes the loop body once. The program reads the signature in
order and can keep a seed in one register while updating the hash in
another. The same design fits a standard SLH-DSA-SHA2-128s verifier in
199 bytes. Its complete witness is 8,222 bytes, including the 7,856-byte
signature. [Instruction set][regscript] · [SLH-DSA verifier][fips]

GSR lets an author define a sequence of stack operations once and call it
from several places. On the two SHRINCS paths, 336 and 514 committed
program bytes expand to 8,279 and 38,462 bytes. The spender pays witness
weight for the short programs. Validation charges for expansion, including
code in branches execution skips. RegScript’s counted loops reuse one
body in place. Code used at two separate sites may have to appear twice.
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

RegScript gives each input its own allowance of 656 units plus four per
serialized witness byte. A wallet can size a spend before it knows which
other inputs will share the transaction. Both SHRINCS witnesses fund the
worst case for their respective signatures. A computation-heavy input
with a short witness may need extra bytes in an annex to pay for its work.
[Work accounting][work] · [SHRINCS bounds][comparison]

GSR pools work across the transaction, so eligible inputs can fund a
neighbor’s expensive check. To know whether an input fits, the wallet
must know what else funds or spends from that pool. GSR’s proposed
prices draw on native benchmarks across 14 systems. RegScript still
needs comparable measurements to calibrate its prices.
[GSR budget][budget] · [BIP 440 benchmarks][440] · [RegScript validation analysis][audit]

## Why the starting allowance is 656

Each input carries at least 164 WU outside its witness. Pricing that
weight at four work units per WU funds the starting allowance and
bounds total funding in a block at 16,000,000 work units. The default
P-521 example spends 3,039 units. Its 596-byte funded witness includes a
343-byte annex and leaves one work unit. [Curve pricing][curves] ·
[Signed P-521 spends][p521]

Every executing input can spend that allowance. A block full of small
inputs can claim it thousands of times. Choosing the starting allowance takes two measurements. How much credit do the intended
spending paths need to avoid padding? How long does a full block of the
most demanding inputs take to verify? [Block-wide work bound][block-work] · [Open measurements][audit]

For the SHRINCS wallet, RegScript makes the hash-based verifiers smaller
and gives the wallet a budget it can calculate per input. For a wallet built around
Falcon or a covenant, the more telling comparison is the cost of its
wide multiplication or its output checks. Those operations draw on
different strengths of the two proposals.
[Implementation comparison][comparison]

[regscript]: ../register-script.md
[work]: ../register-script.md#work-accounting
[curves]: ../register-curves.md#registry-and-work
[p521]: ../studies/custom-curve/README.md#signed-spends
[block-work]: ../validation-dos-audit.md#where-the-register-bound-comes-from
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
