# RegScript vs. Great Script Restoration

A Bitcoin output can commit to a program that checks a post-quantum
signature. How should that program run? Register Script (RegScript)
proposes a new language for Pay-to-Merkle-Root (P2MR) leaves with named
registers, counted loops and instructions for common hash constructions.
Great Script Restoration (GSR) extends Bitcoin's stack language with
restored opcodes and new tools for inspecting transactions and reusing code.
Both are draft soft-fork proposals. [RegScript draft][regscript] ·
[GSR proposal overview][gsr]

## Where RegScript has the advantage

- **Compact hash-based verifiers.** A program can keep a public seed or
  intermediate hash in a named register while reading signature fields in
  order from a single witness item. A counted loop encodes a repeated
  operation once. `CHAIN` advances a hash chain, and `PATH` computes a
  root from a Merkle authentication path. The standard
  SLH-DSA-SHA2-128s example fits in 199 program bytes and an 8,222-byte
  witness, including the 7,856-byte signature. [Instruction set][regscript] ·
  [Standard SLH-DSA verifier][fips]
- **Each input funds its own work.** The allowance is 571 units plus the
  serialized witness size in bytes. The interpreter scans the encoded
  program and runs counted loops directly. The two SHRINCS examples
  each fund the worst case for their signature profile without an annex.
  This gives a wallet a witness size it can plan for before signing.
  [Why 571?](#why-the-starting-allowance-is-571) ·
  [Work accounting][work] · [SHRINCS work bounds][comparison]

## What RegScript gives up

- **Less general computation.** Values in the machine are capped at
  520 bytes and arithmetic works on 64-bit words. Wide arithmetic needs
  multiple operations with explicit carry handling. A counted loop
  reuses one inline body. Reusing a block at several distinct positions
  can require encoding it again. [RegScript draft][regscript]
- **A small witness may need padding.** An input with a computation-heavy
  proof can need an annex to fund verification, even if the transaction's
  other inputs have work to spare. [Work accounting][work]
- **Less control over what a spend commits to.** `SIGHASH` exposes the
  seven Taproot hash types, with a programmable signature site. The
  instruction set exposes the resulting digest and leaves direct checks
  on payment amounts or destinations out of scope. The companion
  delegation draft lets inputs share scoped authorization.
  [Signature rules][sighash] ·
  [Delegation draft][delegation]
- **A new execution model to implement.** Nodes need a separate
  interpreter, and wallets and tools need support for a new bytecode
  and witness format. RegScript has a reference interpreter and signed
  vectors. Its proposed work prices still need native calibration across
  hardware comparable to GSR's.
  [Validation analysis][audit]

## Where GSR has the advantage

- **A broader language built on familiar Script.** The full proposal
  restores operations such as concatenation and bitwise logic, adds
  large unsigned integers, and allows larger stack values. A macro can
  give several call sites the same stack instruction sequence. The
  Falcon-512 prototype shows what that arithmetic buys by expressing
  a polynomial product with a single multiplication of two 2,560-byte
  operands. [BIP 441][441] · [GSR proposal overview][gsr] ·
  [Falcon prototype][falcon]
- **General transaction introspection.** `OP_TX` exposes fields from
  the spending transaction and the outputs it spends. A script can
  select and hash fields for a custom signature digest or enforce rules
  about where the coins can move next, known as covenants.
  [GSR proposal overview][gsr]
- **A benchmarked cost model.** GSR's transaction-wide pool, measured in
  varops, lets eligible transaction weight fund uneven computational
  loads across inputs. The proposed prices draw on native benchmarks
  across 14 systems. [BIP 440][440] · [Full GSR budget draft][budget]

## What GSR gives up

- **Stack bookkeeping and macro expansion.** Scripts still have to bring
  live values to the right stack positions. Macros save on-chain bytes,
  and validation charges for expansion even in branches that execution
  skips. For the two SHRINCS paths, 336 and 514 committed program bytes
  expand to 8,279 and 38,462 bytes, respectively. [SHRINCS prototype][gsr-shrincs]
- **More to account for at the transaction level.** The budget for a
  costly input depends on the rest of the transaction, including which
  inputs qualify to fund the pool and what they spend from it. Large
  stack values and general transaction introspection also broaden the
  consensus changes reviewers need to evaluate. GSR's authors flag
  transaction-ordering incentives as one open question for general
  covenants. [Full GSR budget draft][budget] · [GSR proposal overview][gsr]

## Why the starting allowance is 571

The draft gets **571** from one registered P-521 Schnorr check. The
proposed charge is 769 work units. The 66-byte public key and 132-byte
signature fund 198 of those units when both are carried in the witness,
including a key embedded in the revealed program. That leaves
`769 − 66 − 132 = 571`.
The complete signed example costs 808 units and has a 250-byte witness.
That particular spend needs a starting allowance of 558 to fit without
an annex and has 13 units to spare at 571. [Curve pricing][curves] ·
[Signed P-521 spends][p521]

Every executing input gets the starting allowance, and any instruction
can spend it. A block packed with short inputs can collect it thousands
of times. Before activation, aim for the smallest allowance that covers
the gap between worst-case work and serialized witness bytes for the
spending paths we intend to support without padding.
[Block-wide work bound][block-work]

- **Raise it** if a spending path worth keeping annex-free needs more
  credit under calibrated instruction prices, and native full-block
  benchmarks across hardware show room for the increase.
- **Lower it** if those paths fit with less credit, or if blocks packed
  with small inputs validate more slowly than the deployed Tapscript
  worst case on the same hardware. Paths that no longer fit can use an
  annex to buy work with witness weight. If one operation drives the
  slowdown, revisit its price first. [Validation benchmarks and open measurements][audit]

## A measured comparison with SHRINCS

Both prototypes verify the same SHRINCS signature formats and commit to
a stateful path and a stateless fallback in one output. Each measurement
uses a one-input, one-output transaction. The GSR spend binds the
signature to the transaction through `OP_TX`. The RegScript spend uses a
fresh signature over its `SIGHASH_DEFAULT` digest. [Method and replay][comparison]

| Spending path | Signature | GSR program | RegScript program | GSR spend | RegScript spend |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stateful (BXMSS-8) | 660 B | 336 B | 224 B | 1,447 WU | 1,301 WU |
| Stateless fallback | 5,777 B | 514 B | 231 B | 6,742 WU | 6,425 WU |

The RegScript transactions save 146 weight units (10.1%) on the stateful
path and 317 (4.7%) on fallback. The GSR prototype uses a Taproot control
block, which carries 32 extra bytes for the internal key. The GSR team's
post-quantum design assumes a keyless P2MR output. With the same two-leaf
P2MR framing, the estimated savings from the program and witness encoding
are **114 WU** and **285 WU**. These are size measurements. The prototypes
use different work units, and a matched native timing comparison is still
open. [Measurements and framing breakdown][comparison] · [SHRINCS prototype][gsr-shrincs]

For a wallet that chiefly needs compact hash-based signature checks and
a predictable budget for each input, RegScript has the more direct
design. For a protocol that needs to inspect or constrain outputs,
reuse code at several call sites, or do wide arithmetic, GSR offers a
broader set of primitives. RegScript's reserved instruction encodings
give it a straightforward path to add specific capabilities in later
soft forks if those limits prove constraining. With either design, a
signature scheme that fits the language and its budget can be deployed
as a program after activation. [RegScript upgrade mechanism][extensions] ·
[Signed SHRINCS examples][shrincs] · [GSR proposal overview][gsr]

[regscript]: ../register-script.md
[extensions]: ../register-script.md#scan-for-success
[work]: ../register-script.md#work-accounting
[curves]: ../register-curves.md#registry-and-work
[p521]: ../studies/custom-curve/README.md#signed-spends
[block-work]: ../validation-dos-audit.md#where-the-register-bound-comes-from
[sighash]: ../register-script.md#transaction-signatures
[fips]: ../slh-dsa-sha2-128s-script.md
[comparison]: ../studies/gsr.md
[audit]: ../validation-dos-audit.md
[delegation]: ../scoped-authorization-delegation.md
[shrincs]: ../shrincs-signatures.md
[gsr]: https://mirror.b10c.me/lists/bitcoindev/34b14b4f-7dce-466e-9d80-1af3b465c40fn@googlegroups.com/
[440]: https://github.com/bitcoin/bips/blob/503939b53d032d8d623eb3367cb0aae68c481947/bip-0440.mediawiki
[441]: https://github.com/bitcoin/bips/blob/3a13d60ff202b94b9e02e7c58d6a7e87a94f3899/bip-0441.mediawiki
[budget]: https://github.com/jmoik/bips/blob/0254e6b5728a657575c1015b79682279bb608914/bip-0440.mediawiki#design
[falcon]: https://github.com/bitcoin-gsr/falcon-gsr/blob/71dc1a8cc39a41613e4be586f8cf445b80deffdb/README.md
[gsr-shrincs]: https://github.com/bitcoin-gsr/shrincs-gsr/blob/83ec6cc7f2028736796c44b8cb67019930792ebb/README.md
