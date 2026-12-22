# RV64 instruction checks against Sail

Run `python3 lean/sail/check.py` from the repository root. This separate
check needs Git, Python 3 and the toolchain in [lean-toolchain](../lean-toolchain).
It caches Git objects in `build/sail` and recompiles the required modules
in a fresh directory on every run. The initial fetch needs GitHub access.
The normal Lake build has no additional dependencies.

## Does Sail decode the same instructions and reproduce the linked bytes?

[SailImages.lean](SailImages.lean) proves a round trip for **2,835 instruction
occurrences across 35 images**. It checks every word in order, including
code after a return.

| Source of bytes | Decoder | Images | Words |
| --- | --- | ---: | ---: |
| [Original helpers](../RegScript/RVImage.lean) | `load` | 2 | 77 |
| [Other leaf functions](../RegScript/RVLeaves.lean) | `load` | 25 | 541 |
| [Linked functions and callees](../RegScript/RVLinkedImages.lean) | `loadLinked` | 6 | 954 |
| [Transaction reservation and readers](../RegScript/RV/Reserve/Image.lean) | `loadLinked` | 1 | 185 |
| [Literal loader and entropy callees](../RegScript/RV/Load/Image.lean) | `loadLinked` | 1 | 1,078 |

Each theorem applies [our loader](../RegScript/RV64.lean) to the committed
byte list. Lean inspects the five image modules and requires the
corresponding theorem type for each named byte list. A handwritten
function, `toSail`, translates each resulting instruction to a Sail
constructor using only its decoded fields and its word index. It checks
that registers, immediates and shifts fit. For PC-relative branches and
jumps it reconstructs a signed byte displacement and verifies that adding
it back gives the decoded target.

Sail's full [generated encoder](https://github.com/opencompl/sail-riscv-lean/blob/11d8fa212a60c05dcc9fe5db925dd4d06dad65b5/LeanRV64D/PlatformConfig.lean#L6840)
must then return the original 32-bit word. For MUL and DIVU this holds for
every Sail state where querying the M extension succeeds, returns true and
preserves the state. `mEnabled` constructs such a state by setting the M bit
of `misa`. The proof derives Zmmul availability from M. For all other words
the theorem equates the encoder computation to returning the original word
unconditionally.

For the other direction, [`Decodes`](Execution/Decode.lean) starts with
only the raw word. The generated decoder must select the same constructor
and operands on every state satisfying the RV64IM [profile](Execution/Control.lean)
and leave the state unchanged. This checks the priority of earlier
extension cases, including the hints. The proof specializes two early
extension queries for speed. `early_eq` proves this specialization agrees
with the original queries under three masks checked on each word.

The full generated decoder is deeply nested. [The checker](check.py)
takes the [initial segment through DIV](https://github.com/opencompl/sail-riscv-lean/blob/11d8fa212a60c05dcc9fe5db925dd4d06dad65b5/LeanRV64D/InstsEnd.lean#L278-L2279)
in order and replaces the remaining `none` arm with a parameter. The
proof quantifies over **every possible continuation**, including one that
fails. A word that needs the remaining cases cannot satisfy the theorem.
The generated body also takes the extension query as a parameter.
`Decodes` supplies Sail's `currentlyEnabled`. Reviewers must check this
extraction, its imports and name resolution. Lean does not compile the
omitted suffix or prove a theorem about the extraction script.

These checks concern the named words on this profile. They leave invalid
encodings and other profiles open. The images exercise JAL with destination
x0. The operation proof below also covers a nonzero link destination.

## Do the operations agree after decoding?

[SailBridge.lean](SailBridge.lean) proves equalities of Sail computations for
arbitrary register indices and immediates. For example, `subw_eq` states
that executing Sail's SUBW equals reading the two source registers in order,
computing [rv.subWord](../RegScript/RV64.lean) on their unsigned values,
writing the result, and retiring successfully. The arithmetic proof
compares natural numbers before writing a 64-bit register, so truncation
cannot conceal an oversized result.

| Family | Instructions |
| --- | --- |
| Register arithmetic | ADD SUB AND OR XOR SLTU SLL SRL |
| Word arithmetic | ADDW SUBW SLLW SRLW |
| Immediate arithmetic | ADDI ANDI ORI XORI SLTIU ADDIW SLLIW SRLIW SLLI SRLI SRAI LUI |
| Multiply and divide | MUL DIVU |
| Conditional branches | BEQ BNE BLT BGE BLTU BGEU |
| PC-relative arithmetic and jumps | AUIPC JAL JALR |

Branch proofs compare the condition and the taken byte address. AUIPC uses
the byte PC and a sign-extended upper immediate. JAL and JALR keep Sail's
next-PC lookup and jump handling. JALR reads the old source register and
clears bit zero of the computed target. Both jumps write the link register
only after a successful jump. Separate lemmas check loaded data extension
and the bit slices for stores.

## How do register files correspond?

[Registers.lean](Execution/Registers.lean) relates the model's natural
numbers to the actual typed register map in Sail's sequential state.
`installed` constructs a state for every choice of 31 unsigned 64-bit
register values. `Gprs.read` and `Gprs.write` cover all 32 indices,
including x0. A write updates exactly the selected writable register
and leaves other state such as the PC and memory intact. These lemmas
use the generated `rX_bits` and `wX_bits` accessors.

## How are steps composed?

[Control.lean](Execution/Control.lean) constructs a machine-mode RV64IM
state with landing-pad checks disabled. It proves the M, Zca and Zicfilp
queries needed here and tracks both PC registers through jumps and
`tick_pc`. [Run.lean](Execution/Run.lean) defines a leaf execution.
At each PC it selects a word from the immutable image, confirms both
directions at that Sail state, sets up the four-byte fallthrough and
retires a Sail handler. A failed handler cannot advance the proof.

`simulate` lifts a successful empty-transcript model trace under a
per-instruction `Checked` proof to this execution. It requires the image
to fit at `0x10000`, a matching entry state and a four-byte-aligned return
address. It preserves memory and the ABI's nonvolatile registers and
returns to the caller with the result in a0. The proof works for any
sufficient fuel bound. An encoding round trip alone does not imply
`Checked`.

### Which leaf images return?

[Leaves.lean](Execution/Leaves.lean) checks **ten images with 143 words**
that perform no data-memory accesses. A build check inspects all `load`
theorems in the image inventory, classifies the model instructions and
requires a `Leaf` theorem for every image without loads or stores.
The classification only enforces coverage. `Leaf.returns` proves that
each image returns within its word count for any matching entry state and aligned
return address. It compares the final result with the model and proves
the ABI and memory guarantees above. `Leaf.transfer` also accepts a
shorter bound from an existing model proof. [Rules.lean](Execution/Rules.lean)
checks the data operations and return. [Branches.lean](Execution/Branches.lean)
checks the fallthrough and taken paths at their linked byte addresses.

| Image | Words | Conditional branch |
| --- | ---: | --- |
| `units` | 4 | |
| `blocks` | 3 | |
| `vectorWork` | 6 | |
| `pathBlocks` | 14 | |
| `pathWork` | 14 | |
| `declaredPathWork` | 15 | |
| `chainWork` | 21 | BEQ |
| `declaredChainWork` | 26 | |
| `smaller` | 3 | BLTU |
| `floorLog2` | 37 | BGEU |

[`units_returns`](Execution/Leaves.lean) discharges the trace and
instruction obligations for the four words of `units`. For positive
`width` and `n + width < 2^64`, it proves a0 equals the
[restricted C expression](../RegScript/ChargePrograms.lean)
`(n + width - 1) / width`. It reuses the same
[`call_units`](../RegScript/RV/Charge/Units.lean) as the release audit.

## Trust boundary

[check.py](check.py) reads the pinned
[generated Lean model](https://github.com/opencompl/sail-riscv-lean/tree/11d8fa212a60c05dcc9fe5db925dd4d06dad65b5)
and its [Sail runtime](https://github.com/rems-project/lean-sail/tree/079463134b9c50450b8393e1566a09fc492a34d9)
directly from Git objects. For the operation checks, the script selects
twelve whole `execute_*` declarations from the large `InstsEnd.lean` module
verbatim and retains their namespace opens. It also takes the twelve
matching dispatcher arms from `execute`. The restricted dispatcher
rejects every other constructor. It narrows the imports to the
unmodified arithmetic and base instruction modules and their dependencies.
Reviewers must trust that selection, the resulting name resolution and
the upstream translation of Sail to Lean.

The checker audits theorem dependencies for axioms. Arithmetic and data
conversion allow only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The image, decoder, branch, jump and execution checks also allow
[Sail's platform setting](https://github.com/opencompl/sail-riscv-lean/blob/11d8fa212a60c05dcc9fe5db925dd4d06dad65b5/LeanRV64D/RiscvExtras.lean#L41)
`sys_enable_experimental_extensions : Unit → Bool`, referenced by the
encoder and by `jump_to`. The proofs impose no value on this flag.

The fetch and retirement loop is handwritten. Hardware instruction
fetch, traps, data-memory operations and whole linked executions remain
open. These checks alone cannot establish that the binary running on
hardware implements the verifier.
