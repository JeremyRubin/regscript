# Explored instruction sets and compression designs

These studies record how RegScript’s instruction set, work charges, and
program encoding changed during development. Start with the current draft
for the proposed rules. To reproduce a historical measurement, use its
pinned interpreter and signed transaction. A leaf byte or program size
can recur in different experiments.
[Current Register Script draft](../register-script.md) ·
[Replay guide](../demo/README.md) ·
[Replaying RV64 proofs after relinking](rv64-proof-work/README.md)

## Program sizes

The table at [revision `ef029c35`](https://github.com/JeremyRubin/regscript/tree/ef029c35dcf9c2d7ec1613dd3ae0fedeadf6d6c4)
predates the current SLH-DSA and SHRINCS templates. See the
[current signed sizes](../README.md#measured-sizes) for both.

Across the 56 signed examples in that study the raw programs total
**9,143 bytes**.
Compressing each program in its own level-20 Zstd frame totals **8,978
bytes**. The compact encoder produces 14 smaller funded items. Using
those items and keeping the other 42 programs raw totals **8,507 bytes**.
These totals count the program item alone, including the compact
selector where present. They exclude the witness length prefix and
other witness items. Each example counts once, including examples
that share a verifier. The corpus gives no estimate of usage frequency.

[Per-example sizes](program-sizes.csv) leave the compact column blank
when the encoder returns no candidate. The selected column requires a
smaller item and adequate transaction funding. The script checks both
decoders against the original bytes. To reproduce the measurements,
check out `ef029c35` and run `python3 studies/program_sizes.py` from
the repository root with Python 3.14, Zstd 1.5.7 and the signed
example dependencies.

The [packed leaf timing studies](pricing/README.md#current-packed-leaf)
cover an earlier set of 54 examples. The signed replay
checks the native receipt for each raw program. The [Lean replay](../lean/check_spends.py)
also checks every smaller compact presentation against its own funding.

## Design studies

| Design question | Study |
| --- | --- |
| Which instructions can be synthesized from others, and when does ordering operands save bytes? | [ISA subset and encoding search](encoding/README.md) |
| How much time does it take to run from 64 decoded pages? | [Opt-in P2 streaming verifier](p2-stream/README.md) |
| Can a smaller register language define the opcode semantics? | [RegScript Base and C equivalence](regscript-base.md) |
| Which primitives can express the complete FIPS verifier, and how large are the resulting spends? | [Opcode and program comparison](opcode-design-space.md) |
| How small can the verifier get in compressed stack Script? | [Compact stack programs and signed transactions](compact-fips205.md) |
| How did the flat and result-tape leaves work? | [Historical RegScript profiles](historical-profiles.md) |
| What changes when operations can name registers? | [Batched register verifier](register-leaf-experiment.md) |
| How much do sequential reads and local storage save? | [Witness layout and locals](witness-stream-and-locals.md) |
| How do scalar loops compare with vector instructions? | [Scalar chains, vector maps and the indexed-byte experiment](chain-vectorization.md) |
| How much do the ring verifier layout and upper tree heights cost? | [RING application draft](../layered-ring-signatures.md) · [Signed design comparisons](layered-ring.md) |
| How did the Yukon profiles compare on the flat leaf? | [Digit sums, timings and signed vectors](yukon-register.md) |
| How does curve selection compare with field arithmetic in Script? | [Curve BIP and signed spends](../register-curves.md) · [Native measurements](custom-curve/README.md) · [Finney-384 arithmetic](finney384.md) |
| Which signed programs need wide arithmetic, and what does conversion between Script numbers and wire bytes cost? | [Arithmetic use, matched multiplication costs and encoding alternatives](arithmetic/README.md) |
| How do bounded stacks, circular histories and batched routine calls compare on the main leaf? | [Stwo and signed Finney results, including GSR and tape controls](declared-deque-results.md) · [Earlier circular-buffer experiments across the corpus](circular-buffers.md) |
| How do the same SHRINCS signatures compare under Register Script and GSR? | [SHRINCS application BIP](../shrincs-signatures.md) · [Matched two-leaf spends](gsr.md) |
| How do loop encoding and compression affect STARK validation memory, work, and weight? | [Recursive Stwo and GSR comparison](stark/README.md) |
| Which GSR byte-string operations does Register Script use? | [Byte operations and work charges](../register-script.md#byte-strings-and-bitwise-operations) |

## Earlier compressed stack Script drafts

The compressed stack design expands encoded bytes before tapscript parsing.
Its [codec rationale](compressed-tapleaf.md#rationale) compares repeated
byte strings and reusable macros. The prototype used the following
instruction and accounting proposals.

| Draft | Operation |
| --- | --- |
| [Compressed Tapleaf](compressed-tapleaf.md) | Encode repeated bytes inside a committed Script |
| [Resource accounting](resource-accounting.md) | Charge operations against physical input witness bytes |
| [Script-path sighash](pushsighash.md) | Obtain the current transaction signature digest |
| [Vector SHA256](sha256v.md) | Hash an ordered sequence of stack elements |
| [Indexed SHA256](indexed-sha256.md) | Advance addressed hash chains and fold binary Merkle paths |
| [Bit unpacking](unpack.md) | Extract fixed-width symbols from a packed value |

The [replay guide](../demo/README.md) covers the historical fixtures.
The [validation cost analysis](../validation-dos-audit.md) compares the
stack and register designs with deployed tapscript under a block-wide budget.
