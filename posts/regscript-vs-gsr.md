# RegScript vs. Great Script Restoration

The usual SHRINCS spend carries a 660-byte signature. To check it, the
Register Script prototype needs a 224-byte program. The Great Script
Restoration prototype needs 336 bytes. Both verify the signature. Where
does the difference come from?

Register Script gives the verifier named registers, counted loops and
instructions for hashing. Great Script Restoration (GSR) proposes restoring
wider arithmetic and byte operations to Bitcoin’s stack language. The
GSR prototypes we tested also support code reuse and transaction inspection.
[RegScript draft][regscript] · [GSR proposal overview][gsr]

We measured signed SHRINCS spends and replayed the same Recursive Stwo
proof in both interpreters. A wider `REPEAT` and compression made the
tuned RegScript spend 23.2% lighter overall and roughly 4.9 times as
fast as the GSR spend. After subtracting the common proof and hints,
the remaining weight fell by 59.2%. GSR has a different advantage
when code is reused at distant sites or an operation needs wide values.

## A measured comparison with SHRINCS

Both prototypes implement SHRINCS, a hash-based signature scheme with
two spending paths. The wallet normally signs with one of 256
one-time keys. It can use a larger stateless signature as a fallback. We
compared one-input, one-output transactions for both paths. Each verifier
checks a signature over its own transaction digest. Changing the payment
invalidates the signature. [Method and replay][comparison] · [Signed examples][shrincs]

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

## A measured comparison with Recursive Stwo

The GSR project mined its Recursive Stwo spend on an activated regtest
node. We took its original 224,896 bytes of proof and hints and replayed
them in RegScript. Each build made 9,491 SHA-256 calls. We timed parsed
transactions on one Apple M4 using the same Core ARM SHA-256 backend.
The timed path includes script-path commitment checking, metering and
RegScript decompression. RegScript reused a preallocated workspace.
Peak decode storage is the additional buffer for decoded instructions.
[GSR verifier and measurements][stwo-source] · [RegScript study][stwo-study]

| Verifier | Transaction weight | Weight beyond proof and hints | Median validation | Peak decode buffer |
| --- | ---: | ---: | ---: | ---: |
| GSR regtest spend | 370,387 WU | 145,491 WU | 39.06 ms | — |
| RegScript, whole-leaf LZ4 | 284,295 WU | 59,399 WU | 7.96 ms | 882,311 B |
| RegScript, 64 KiB blocks, one pass | 299,544 WU | 74,648 WU | 7.96 ms | 94,906 B |
| RegScript, 24 KiB blocks, two passes | 320,338 WU | 95,442 WU | 8.18 ms | 94,906 B |

The full weight includes the same 224,896 unframed proof-and-hint
bytes in every spend. Subtracting that payload leaves the verifier
program, witness framing, control block, and base transaction. The
whole-leaf build saves 86,092 WU, or **23.2% of the GSR transaction
weight and 59.2% of its weight beyond the shared payload**.

The two original proof files total 183,756 bytes. Using their file
sizes as the baseline also counts the size difference from preparing
the on-chain proof and hints. On that basis, the whole-leaf build
reduces the remaining weight from 186,631 to 100,539 WU, a 46.1% saving.
[Original proof fixtures][stwo-fixtures]

The eight query iterations have the same operation schedule. A wider
inline `REPEAT` holds one copy of their body. Independent compressed
blocks let the interpreter decode that body once for execution and
replay it in place. Several encodings can produce the same bytecode.
The spender picks the encoding and commits to its bytes. The chosen
encoding determines its weight and expansion cost.

The one-pass leaf rejects `SUCCESS` markers. The two-pass leaf preserves
the whole-program `SUCCESS` scan and decodes blocks again for execution.
Both experimental leaves omit `SIGSITE`. The timing runs used five work
units per witness byte for streaming. The 24 KiB two-pass build also
passed at four units per byte with 10,756 units left.

The pinned GSR verifier reuses 128 bodies across 26,625 calls. A function
can be called from unrelated parts of the script, even when their data
dependencies and witness reads prevent combining them into a loop.
Flattening Stwo and compressing independent blocks raised the RegScript
spend to 408,237 WU. Block boundaries cut off the long matches between
query bodies. The pinned GSR interpreter also copies and scans the body
on each `OP_INVOKE`, so a faster call path could change the timing gap.
[GSR function compiler][stwo-functions] · [Pinned interpreter][gsr-invoke]

## What else can the language express?

A Falcon verifier needs a polynomial product. The GSR prototype computes
one with a single multiplication of two 2,560-byte operands. A RegScript
value holds up to 520 bytes, and arithmetic operates on 64-bit words. To
do wide arithmetic there, an author has to split the operands and manage
the carries. [Falcon prototype][falcon] · [Restored opcodes][441] · [RegScript limits][regscript]

The large-value difference also shows up in proof verification. The GSR
project has a full RISC Zero succinct receipt spend. In a RegScript
experiment, we tried a chained commitment to handle a 10,544-byte
coefficient message with the draft’s 1,024-byte `HASH` input limit.
That change needs agreement between the prover and verifier.
[GSR RISC Zero verifier][risc0] · [Register Script hashing][hash]

A vault has a different need. It must check where the money goes next.
GSR’s `OP_TX` lets a script read a transaction field directly. In the
current RegScript vault, the witness supplies the necessary fields. The
script constructs the outputs it permits, rebuilds the transaction digest,
and checks it against `SIGHASH`. Both designs can enforce the destination.
The RegScript example pays in program and witness bytes to recover
information that GSR exposes directly.
[RegScript vault walkthrough](../web/editor/introspection.md) · [Signature rules][sighash] · [GSR proposal][gsr]

## Who pays for verification?

RegScript gives each input its own allowance of 571 units plus one per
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

The Stwo spend uses 37.8% of the pinned GSR node’s allowance. The
tuned whole-leaf RegScript build needs about 3.95 work units per
witness byte after the fixed credit. The draft gives it one. Four
units fund the compressed spend in the experiment. Those figures
describe headroom on one proof. A comparison of consensus limits
would price both designs against the same worst-case block validation
target. [GSR cost report][stwo-cost]

## Why the starting allowance is 571

One P-521 Schnorr check costs 769 units under the draft price. Revealing
its 66-byte key and 132-byte signature pays for 198 units, leaving
`769 − 66 − 132 = 571`. In the complete example, a 250-byte witness funds
an 808-unit spend with 13 units to spare. [Curve pricing][curves] ·
[Signed P-521 spends][p521]

Every executing input can spend that allowance. A block full of small
inputs can claim it thousands of times. Choosing the starting allowance takes two measurements. How much credit do the intended
spending paths need to avoid padding? How long does a full block of the
most demanding inputs take to verify? [Block-wide work bound][block-work] · [Open measurements][audit]

## Conclusion

RegScript makes the tested SHRINCS spends smaller and gives the wallet
a budget it can calculate per input. For Recursive Stwo, wide loops and
compression deliver a smaller spend and faster validation on the same
proof. The streaming build shows that the verifier can keep the hot loop
body in place with a 94,906-byte decode buffer.

GSR's case is strongest when code reuse crosses unrelated callsites or
when a program needs wide arithmetic, large values or direct transaction
inspection. The Stwo result gives us a concrete reason to pursue tuned
RegScript for regular, hash-heavy verifiers. Choosing its work allowance
still depends on how much validation work a full block can impose.

[regscript]: ../register-script.md
[hash]: ../register-script.md#hashing-and-merkle-paths
[work]: ../register-script.md#work-accounting
[curves]: ../register-curves.md#registry-and-work
[p521]: ../studies/custom-curve/README.md#signed-spends
[block-work]: ../validation-dos-audit.md#where-the-register-bound-comes-from
[sighash]: ../register-script.md#transaction-signatures
[fips]: ../slh-dsa-sha2-128s-script.md
[comparison]: ../studies/gsr.md
[audit]: ../validation-dos-audit.md
[shrincs]: ../shrincs-signatures.md
[stwo-study]: ../studies/stark/README.md
[stwo-source]: https://github.com/zkpinbtc/gsr-stark-verifier/tree/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo
[stwo-functions]: https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/README.md#script-implementation
[stwo-cost]: https://github.com/zkpinbtc/gsr-stark-verifier/blob/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/reports/cost-report.json
[stwo-fixtures]: https://github.com/zkpinbtc/gsr-stark-verifier/tree/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/recursive-stwo/vendor/bws-bitcoin/data
[gsr-invoke]: https://github.com/jmoik/bitcoin/blob/d2799052604eb138c5a79acf88514a0c8b07f4ef/src/script/interpreter.cpp#L2376-L2427
[risc0]: https://github.com/zkpinbtc/gsr-stark-verifier/tree/a10f734e3df355d4db4c45fb9c42f25bc0b50c9c/risc0-succinct
[gsr]: https://mirror.b10c.me/lists/bitcoindev/34b14b4f-7dce-466e-9d80-1af3b465c40fn@googlegroups.com/
[440]: https://github.com/bitcoin/bips/blob/503939b53d032d8d623eb3367cb0aae68c481947/bip-0440.mediawiki
[441]: https://github.com/bitcoin/bips/blob/3a13d60ff202b94b9e02e7c58d6a7e87a94f3899/bip-0441.mediawiki
[budget]: https://github.com/jmoik/bips/blob/0254e6b5728a657575c1015b79682279bb608914/bip-0440.mediawiki#design
[falcon]: https://github.com/bitcoin-gsr/falcon-gsr/blob/71dc1a8cc39a41613e4be586f8cf445b80deffdb/README.md
[gsr-shrincs]: https://github.com/bitcoin-gsr/shrincs-gsr/blob/83ec6cc7f2028736796c44b8cb67019930792ebb/README.md
