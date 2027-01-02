# Reviewing the release proofs

The current model checks [routine calls](RegScript/ReleaseCalls.lean)
and [batch replay](#why-can-a-batch-safely-replay-its-payload)
with one cursor array for the entire program. The
[coverage notes](README.md#coverage-of-the-current-release)
give the commands for rebuilding and independently checking the proofs.

The [generator](GenerateC.lean) writes **132 verifier functions**
across eight [translation units](../interpreter/Makefile) and their
local headers, plus **31 functions** and **seven sequence tables** in
[the compact decoder](../p2mr-program-compression/z16.c).
The committed C builds without Lean. Platform selection, record layouts
and the optional host backends remain separate.

In [pages.c](../interpreter/pages.c), Lean generates `rs_page_read` and
`rs_scan_decoded`. Review the four handwritten functions separately.
`rs_page_reads_init` builds the page lifetimes, `page_span` checks them,
`rs_page_instruction` identifies the spans to check and `rs_scan_program`
sets up the public scan.

Nine other handwritten functions in those units and headers handle
streamed operands, framing, transaction fields and bank operations.
The [coverage test](check_source_changes.py) names all thirteen by
file. The portable [SHA-256 implementation](../interpreter/sha256.c)
and [host adapter](../interpreter/host.c) are separate translation units.

Use the [review checklist](#reviewing-a-change) to check three separate claims.

1. **Did we compile the intended source?** `lake exe generate_c --check`
   compares each marked region byte for byte. The [coverage test](check_source_changes.py)
   enumerates Clang function definitions in the release units and checks
   that each lies inside its own region, except for the thirteen
   listed functions. The test rejects additions to or omissions from that list.
2. **How did the compiler parse it?** A Lean function predicts a typed
   syntax tree from the program without calling the printer. The kernel
   compares that tree with [Clang's JSON](RegScript/CSourceTree.lean)
   after preprocessing. The comparison retains conversions, operand order,
   case labels, assignments, loop structure and partially filled arrays.
   This checks the actual generated definitions for the selected build.
3. **What behavior follows?** Look for a theorem about a program's
   evaluation on arbitrary inputs. A tree equality alone says nothing
   about the meaning of a load, a host call or an arithmetic operation.
   Some proofs evaluate the same operations that the generator lowers.
   Others use a separately written model of a fixed sequence of operations.
   In that case, review the model against the sequence even when all the
   source checks pass.

For memory safety, start with [discarded loads](#can-a-discarded-load-still-fault),
[placement independence](#does-changing-addresses-change-the-result)
and [remaining failure modes](#what-could-still-slip-through).

## Extended instructions

The default `0xda` interpreter runs [one grammar](../register-script-introspection.md).
[ReleaseHost.execute](RegScript/ReleaseSpend.lean) passes the transaction,
index, annex flag and authenticated input paths to the
[instruction reader and evaluator](RegScript/Extensions/Instructions.lean).
The [signed replay](ReplaySpends.lean) extracts the selected path from
the same control block used for authentication.

The 132 verifier functions include [six generated handlers](RegScript/Verifier/Programs/ExtensionOps.lean)
checked by [direct Clang tree equality](RegScript/Extensions/Source.lean).
The [walker](RegScript/Verifier/Programs/Extensions.lean) dispatches
streams, joins and bank operations before its shared cases. The
[CHAIN reader](RegScript/Verifier/Programs/Hash.lean) handles both
witness and indexed inputs. [BankSource](RegScript/Extensions/BankSource.lean)
checks trees for handwritten bank, field and numeric operand helpers.
Its ring proofs assume admitted storage and successfully read counts.

The [operation proofs](../register-script-introspection.md#verification)
address state encoding, framing, costs, field selection and the effect
of changing the live range. The host must supply authenticated paths
and a consistent transaction. Tests cover the transaction callback,
external cell traversal, host digest routing and portable SHA-256.

[`TxGet.totals_eq`](RegScript/Extensions/TxGet.lean) specifies the
fields `SPENDING_TOTAL` and `TX_FEE` as eight-byte little-endian
words. It assumes a representable input sum
that covers all outputs. Under those assumptions,
[`spending_sub_fee`](RegScript/Extensions/Instructions.lean) recovers
the output sum by subtraction. The host computes or retains the totals
once per transaction. The equality proofs specify their values and
leave the cache implementation to the host.

The [active source comparison](RegScript/CSource/Public/Active.lean)
uses the physical driver and specialized handler models. It does not
establish a general semantics for arbitrary C, compiler correctness
or the correctness of a host implementation.

### Which interpreter do the proofs compare?

[Headline.base_active](RegScript/ActiveBase.lean) compares resident Base
with [public execution](RegScript/ReleaseSpend.lean). It covers a failed
authentication, a failed admission, a failed execution and every field
of an accepted receipt. The caller provides the transaction, original
witness, authenticated path service and input budget. The proof makes
no workspace assumption. For a successfully authenticated envelope,
[Spend.rows_eq](RegScript/Nano/Symbolic/Spend.lean) equates compiled
witness acceptance with that same public execution.

The [headline comparisons](RegScript/Headline.lean) use the active grammar.
`nano_base_eq` compares integrated Nano with Base for any common resident
decoder. `source_nano_eq` and `scheduled_source_eq` add the source model's
workspace and host contracts. The [physical reader](RegScript/CSource/Physical/README.md)
checks bounded programs up to 4,000,000 bytes. The physical machine
rereads the selected branches, iterations and callees by byte range.
The [header proof](RegScript/CSource/Physical/ActiveHeader.lean)
connects each physical transition to the selected instruction. The
[stack proof](RegScript/CSource/Physical/ActiveWalk.lean) follows nested
calls, loops and batch cursor slots. The [driver proof](RegScript/CSource/Physical/ActiveNative.lean)
rules out undefined transitions under the workspace assumption and
relates the resulting receipt to `Extensions.run`. The
[active check](CheckActive.lean) requires both public execution paths
to call this driver.

Two regressions illustrate why CI checks the endpoints of each proof.

- The [active CHAIN handler](RegScript/CSource/Physical/ActiveChain.lean)
  reads the state and digit before the prefix. The scalar reader used
  to require two ordinary values, rejecting signed spends with witness
  and indexed operands even while its own equivalence proofs passed.
- The active scanner recognizes assigned instructions before testing
  for structural SUCCESS. The earlier scanner could accept the feature
  tour during preflight. [Scan classification](RegScript/ActiveScan.lean)
  distinguishes that exit from ordinary completion even for a program
  that executes no instructions. Tests require ordinary completion for
  each signed fixture and check intentional markers separately.

CI runs [active model agreement](README.md#replay-current-spend-fixtures)
separately from kernel replay. A missing active theorem or a receipt
mismatch fails that check even if all the earlier theorems pass.
The [independent checker](CheckActive.lean) requires
`Headline.base_active` to connect every resident Base receipt to
`ReleaseHost.execute`. It also checks the conclusion of `Spend.rows_eq`
against public execution with the host's input paths. The checker applies
the same axiom list to every comparison, including the integrated Nano
verifier and transaction settlement.
Only Lean's standard propositional extensionality, choice and quotient
axioms are permitted. The word, meter and circuit proofs use bit and
carry lemmas and kernel-checked normalization. Nano uses the expression
types and [circuit translation lemmas](RegScript/Nano/Circuit/Circuit.lean)
in Lean's `Std.Tactic.BVDecide` library. The proofs do not invoke the
`bv_decide` tactic or `native_decide`.

The [RV64 replay](sail/README.md#extended-verifier) checks the same
instruction set on the linked verifier. [HeadlineRV64](HeadlineRV64.lean)
states the public comparisons with `Scheduled.active`,
`CSource.Public.activeScheduled` and the standalone and pooled entries.
The [four Zstd returns](CheckSailImage.lean) use the same image but
separate caller contracts. The [older C-source theorem](README.md#reproduce-the-previous-complete-c-source-theorem)
uses its own historical sources. The RV64 checks take no proof or
machine code from that checkout.

## Host status

The [public adapter](../interpreter/host.c) distinguishes
`RS_INVALID` (0), `RS_VALID` (1) and `RS_HOST_ERROR` (2).
[HostStatus](RegScript/CSource/HostStatus.lean) checks the Clang trees
for the six original callbacks and the guard for missing required services.
The transaction reader is required only when a program requests its data.
Authentication, signature message construction and explicit-domain
validation can reject the input. The other three callbacks report
completion. A successful Schnorr service can write a negative verdict
through its output pointer.

`cost_layout` and `input_cost_source` check the constants, field order
and complete Clang tree of `rs_input_cost`. The wrapper reserves one
input, returns its ticks and reports only the allowance above `164 + W`
as extra weight. This checks the source against a typed syntax tree.
The [reservation proof](RegScript/CSource/Reserve/Entry.lean) covers
the callee's execution.

`verdict_step` and `completed_step` evaluate the two imported status
helpers. `classify` proves that any reported service failure or nonzero
workspace error overrides either kernel result. This holds for every
sequence of callback replies. The proof starts from those replies, the
kernel verdict and workspace status. It assumes correct callback
implementations, valid pointers and storage, and checks selected
guards in `rs_verify_spend`. It does not verify the whole host adapter.

## Generated readers

[`ReaderPrograms.lean`](RegScript/ReaderPrograms.lean) defines a counted
byte reader and a page lookup. [`HighBit.lean`](RegScript/HighBit.lean)
defines two implementations of the index of the highest set bit.
For these three functions, review two independent checks.

1. **Does the program implement the specification?** Lean evaluates
   the program directly. The existing wire proofs use that evaluation.
   For example, `read_u32_eq` covers every byte string, including
   invalid input and the exact unread suffix on success.
2. **Did the same program reach C?** The [printer](RegScript/ReaderPrinter.lean)
   writes ordinary C into marked regions of the production files.
   [`cTree!`](RegScript/CSourceTree.lean) asks Clang to parse those
   files after preprocessing. The kernel checks equality between the
   imported tree and a [structural interpretation](RegScript/ReaderTrees.lean)
   of the program. This interpretation never calls the printer. It
   includes branch order, loads, operators, implicit conversions and
   the store through `out`. CI also checks the generated text byte for
   byte, so even a formatting change must come from the printer.

The tree comparison checks the concrete functions in this build.
It relies on Clang, the selected flags and headers, the JSON importer
and its normalization. For example, it keeps the order of operands
and removes parentheses after Clang has resolved the grouping.
Review how each restricted operation maps to a tree and how Lean
evaluates it. The kernel has no general semantics for C, the ABI,
host builtins or the emitted machine code. In particular, a mistake
shared by both the evaluator and the structural interpretation can
survive a round trip. The specification proofs are a separate check.

The [arithmetic checks](RegScript/ReaderBounds.lean) walk the reader
expressions themselves. For example, replacing the threshold 2 with
`2 - (0 - 1)` leaves its value unchanged in Lean's natural numbers.
C evaluates the expression as 3. A matching pair of syntax trees
would miss this difference. `pageSlot_safe` requires the subtrahend
to fit at **each** subtraction, so that edit fails. The same checks
cover nonzero divisors, multiplication bounds and shift counts.
`uleb32_safe` checks the digit shift after the high-byte guard in every
iteration. Ordinary inputs must fit a nonnegative 32-bit signed integer.
The cast before the shift lets a valid digit use all 32 unsigned bits.

| C function | What the proof checks | What to review |
| --- | --- | --- |
| [`page_slot`](RegScript/ZstdNativeOutput.lean) | `page_slot_source` checks the tree. `slotAt_eq` proves the wire choice. `slot_load_bounds` checks the actual one- or two-byte access for a page present in an admitted item. | Inspect the backed tape, the pointer calculation and [`le16`](RegScript/ZstdPrimitives.lean). Equal slot values alone cannot rule out a masked extra load. |
| [`rs_byte` and `rs_take`](RegScript/CSourceReaderCore.lean) | [`byte_eq` and `span_eq`](RegScript/CSource/Memory/CursorProof.lean) compare the two imported programs with the ordered cursor operations for every initial reader and output. | Review the [pointer model](RegScript/CSource/Memory/CursorIR.lean). A live reader bounds the unsigned arithmetic. The readable allocation, reader and any writable output are disjoint. |
| [Resident byte reads](RegScript/CSource/Walk/ProgramReader.lean) | The imported `rs_peek` and `rs_next` return the same byte as a successful `rs_byte`. Only `rs_next` advances. | The caller must have a live reader with a byte remaining. The [other four helpers](RegScript/CSource/Walk/ReaderBounds.lean) check pointer arithmetic and frame restoration under a single backed program allocation, separate objects and bounded offsets. |
| [`rs_uleb32`](RegScript/Header.lean) | The [two parsers](RegScript/CSource/Memory/UlebProof.lean) select the same release declaration. [`execute_live`](RegScript/CSource/Memory/UlebCursor.lean) gives the cursor, return bit and output store at any live offset. | Review the [loop evaluator](RegScript/CSource/Memory/UlebIR.lean) and byte promotions. The [header proof](RegScript/CSource/Directory/Reader.lean) compares the mask and default sentinel with `HeaderRules.read`. |
| [`rs_compact`](RegScript/CSourcePolicyRead.lean) | [`read_iff`](RegScript/CSource/Memory/CompactIR.lean) characterizes the accepted trees across all three generated layouts. `compact_execute` preserves the store even on noncanonical encodings. `compact_step` compares the caller's view with `VM.readCompact`. | Review the mapping of the [counted loop](RegScript/CSource/Memory/CompactRun.lean) to successive bytes of a borrowed span and the width-dependent minimum. |
| [`floor_log2`](RegScript/ZstdPrimitives.lean) | `floor_log2_source` and `portable_floor_log2_source` check both trees. [`highBit_eq`](RegScript/HighBit.lean) proves the `BitVec.clz` calculation and the shift loop both give `Nat.log2` for every positive 32-bit input, within 32 loop tests. | Check the nonzero input contract of `__builtin_clz` and the target's unsigned width. The selector requires 32-bit `unsigned` for the builtin. `Z16_FORCE_PORTABLE` exercises the loop on the same host. |

### Two examples you can check

In [`page_slot`](../p2mr-program-compression/z16.c), each replacement
slot occupies six bits. The tape `40 10 03` gives pages 64, 65 and 66
slots 0, 1 and 49. The third choice starts four bits into the second
byte. Reading one byte there gives slot 1 and evicts page 65.
A match from page 65 can now fail. The [decoder tests](check_zstd.py)
compare this example against the tape `40 10 00`, which really does
specify slot 1.

In [`rs_uleb32`](../interpreter/memory.c), four continuation bytes
leave room for four more bits. A fifth byte of 15 is legal. Changing
`byte > 15` to `byte >= 15` would reject `ff ff ff ff 0f`, the canonical
encoding of the largest 32-bit unsigned integer. Higher-level consumers
may impose tighter limits.

The [loop evaluator](RegScript/CSource/Memory/UlebIR.lean) runs the
imported `rs_byte` before each digit. It tracks a 32-bit accumulator
and records a store separately from the return bit. The [arithmetic
proof](RegScript/CSource/Memory/UlebWidth.lean) shows why the last
shift loses no bits. The [cursor proof](RegScript/CSource/Memory/UlebCursor.lean)
relates this execution to the [reader operations](RegScript/CSource/Memory/Uleb.lean)
and then to the independent `Header.readU32` parser. The five-step
simulation must reach a return or a false loop condition.

A caller that discards failed reads can miss an important difference
between the two integer helpers. The [CompactSize proof](RegScript/CSource/Memory/CompactCursor.lean)
keeps the cursor and store until the caller checks the return bit.
Here each byte string starts at the reader's current position.

| Helper | Input | Result | Bytes consumed | Output |
| --- | --- | --- | ---: | --- |
| `rs_uleb32` | `ff ff ff ff 0f` | Success | 5 | 4,294,967,295 |
| `rs_uleb32` | `ff ff ff ff 10` | Overflow | 5 | Unchanged |
| `rs_uleb32` | `ff ff ff ff` | Truncated | 4 | Unchanged |
| `rs_uleb32` | `80 00` | Redundant digit | 2 | Unchanged |
| `rs_compact` | `fd fc` | Truncated | 1 | Unchanged |
| `rs_compact` | `fd fc 00` | Noncanonical | 3 | 252 |
| `rs_compact` | `fd fd 00` | Success | 3 | 253 |

The [source change tests](check_source_changes.py) edit temporary
copies. Changing a C comparison, store, load threshold, increment,
initializer, price or platform branch must break the tree check.
A second test reimports an extra `*out` store before `rs_uleb32`
rejects a redundant digit. That edit must fail `UlebIR.step`.
Changing the *Lean* thresholds and regenerating matching C must pass
the tree checks and then fail in
`early_width` and `slotAt_eq`. The slot mutation also includes the
underflow above. Run `python3 -B check_source_changes.py`
from `lean/` after `lake build`.

## Linked RV64 verifier

The [current link check](check_rv64.py) rebuilds the interpreter,
decoder and memory routines with Clang and LLD. It compares the flat
binary with the [committed SHA-256 digest](RegScript/RV/Verifier/current.sha256).
[Sail and Unicorn](sail/README.md#extended-verifier) use this same
check before testing the current link.

**Current verifier.** The [entry gate](RegScript/RV/Verifier/Entry.lean),
[funded return](RegScript/RV/Verifier/PooledEntry.lean) and
[batch ID decision](RegScript/RV/Verifier/BatchId.lean) refer to the
[current image](RegScript/RV/Verifier/Image.lean). The [header tests](RegScript/RV/Verifier/Markers.lean) locate the
table entry for the effect group and follow both retired timelock bytes
from that destination to SUCCESS without an operand read. The
[mapped table proof](sail/VerifierMarkerDispatch.lean) starts with
the header already split and checks the indirect jump on the Sail CPU.
The [Schnorr checks](RegScript/RV/Verifier/Schnorr.lean) cover
the callback status, the literal comparison, the register length gate
and the final word comparison. They start at internal program counters
with the indicated register values. The [Sail execution checks](sail/VerifierDecisions.lean)
lift the marker path, failed callback and literal and word comparisons
to CPU steps on this image. The [handler proof](sail/WalkExecAllSchnorr.lean)
covers operand reads, pricing, the host call and both expectation paths.
A failed callback returns false without loading the output. A completed
callback can satisfy a negative expectation. The [register comparison](sail/ExecPolicySchnorrClaim.lean)
checks the width before reading any claim byte and matches exactly the
[canonical predicate](sail/ExecPolicySchnorrWord.lean). Neither form writes
a register or pushes to a bank.

The [public entry proofs](#public-verifier-execution) follow both
resident verifier entries through return. The driver reads the page
tracker once after directory scanning and bank setup. With a null
tracker the [ordinary](sail/WalkExecInvoke.lean) and
[batch](sail/WalkExecBatchCode.lean) paths skip the probe. A nonnull
tracker invokes a separate page check outside these execution proofs.
The RV64 link covers the internal kernels. See the [host boundary](RegScript/CSource/HostStatus.lean) for
the source checks on the public service adapter.

The [current verifier and decoder](RegScript/RV/Verifier/Image.lean)
start at `0x10000`. The [layout proof](RegScript/RV/Verifier/Code.lean)
places read-only data at `0x1bca0` immediately after the last instruction. The
[memory words](sail/Libc/Words.lean) encode the four linked
[memory routines](../interpreter/rv64/memory.S). The link check regenerates and compares both the instruction
blocks and the read-only data in this checkout.

The [separate Sail build](sail/README.md) checks decoding and encoding
at **12,072 verifier and decoder instruction positions**. The memory
routines contribute another 41. Four jumps at `0x40000` through `0x4000c` lead to
37 instructions starting at `0x40020`. The intervening addresses
remain external targets for `malloc`, `calloc`, `realloc` and `free`.
The [fetch proof](sail/Libc/Fetch.lean) places both code regions in
one image, `Libc.linked`. It skips the four allocator slots when
checking instructions.

[Linked simulation](sail/VerifierFetch.lean) transfers a terminating
model trace to Sail given a ready CPU and RAM covering the bytes it
reads. The simulation alone does not establish termination.

The [memory call proofs](sail/Link/Memory.lean) check the call
arguments and continue from every return satisfying the specified
effects. [`Path.execute`](sail/Libc/Run.lean) runs the library
instructions through the return. [`Libc.memory`](sail/Libc/Execute.lean)
then resumes the caller from that actual CPU state, including changes
to caller-saved registers. This discharges the four memory contracts
in the public RV64 executions. See the [routine summaries](sail/README.md#how-does-a-memory-call-run)
for the results at each address. Native builds still use the platform
library. Execution assumes immutable code, flat little-endian data
RAM, the RV64IM profile and a handwritten fetch and retirement loop.

The following paths have proofs of execution for their stated inputs.

* [Standalone](sail/VerifierEntry.lean) and [pooled](sail/VerifierPooled.lean)
  initial argument failures reach the caller with the ABI registers,
  failure result and specified memory effects.
* [Control validation](CheckSailImage.lean) matches the imported C guard
  to the [linked length and header checks](sail/VerifierControl.lean).
  Starting after the optional annex, malformed lengths and every header
  other than `0xdb` return false to the saved PC.
* [Reader comparisons](sail/Readers.lean) and
  [CompactSize](sail/Readers/Compact.lean) relate imported C reads to
  Sail via the [relocated bodies](sail/VerifierLeaf.lean).
* [Batch dispatch](sail/VerifierBatch.lean) checks the ID, argument scan
  and scan outcome. [Invocation](sail/VerifierInvoke.lean) checks the
  inlined routine entry given the argument-loop result.

### Compact Zstd in the release image

The [four entry proofs](sail/README.md#what-do-the-paged-abi-proofs-cover)
start at the actual public symbols. They establish the return status
for arbitrary decoder inputs under the respective CPU, memory and
visitor contracts. The [combined runs](sail/Libc/Paged.lean) for the
size query, resident decode and planner reach the caller without a
host reply. Only an enabled visitor can interrupt the P2 decode.
The intermediate checks below show where the
[direct block](sail/README.md#where-does-direct-compact-zstd-execution-stop)
and [FSE reader](#how-does-an-fse-header-become-a-table) enter that argument.

* [Direct compact Zstd](sail/ZstdInvoke.lean) reaches the block call
  on a matching prefix for positive requests up to 128 KiB with
  nonnull work and output. A [mismatch](sail/ZstdMismatch.lean)
  returns false. The [block proofs](sail/ZstdBlockRun.lean) reject
  truncated literal headers, check raw and RLE lengths, and reach the
  sequence decoder or the literal emission call. For a [matching size
  byte and exactly one block byte](sail/ZstdBlockDirect.lean), the
  linked decoder returns false after clearing the stack-local output descriptor.
  The [resident emitter](sail/ZstdEmitRun.lean) checks inline, `memcpy`
  and `memset` transfers. With zero sequences the [single-run verdict](sail/ZstdRepeatVerdict.lean)
  checks the payload bound and exact output size for all three
  literal header widths. On success [every output byte](sail/ZstdRepeatRun.lean)
  equals the repeated byte, up to 128 KiB under the two fill contracts.
  [Raw literals alone](sail/ZstdRawRun.lean) always reject because the
  payload bound and the exact output size cannot both hold. The proof
  tracks bytes copied before failure and requires disjoint `memcpy`
  spans. These results assume mapped input and output above the stack.
  For raw or RLE literals with a nonzero sequence marker, the
  [header proof](sail/ZstdSequenceRun.lean) covers count decoding,
  capacity and mode validation. [`zstdDirectSequenceHeader`](CheckSailImage.lean)
  compares the public direct decoder with [`seqHeader`](RegScript/ZstdSequences.lean)
  after checking the compressed payload bound. It assumes a canonical
  size prefix, a complete raw or repeated literal section and a nonzero
  first sequence-count byte. All following bytes are arbitrary. On this
  path the decoder starts with no prior tables. The
  [storage conditions](sail/Zstd/Sequence/Layout.lean) include all
  three table regions, deeper stack space and the linked constants.
  [Rejection](sail/Zstd/Sequence/Failure.lean) returns false through
  the enclosing frames. [Success](sail/Zstd/Sequence/Header.lean)
  reaches the first offset-symbol lookup with the reference input,
  tables, indices, remaining bits and sequence count. The
  [initial index proof](sail/Zstd/Sequence/Initial.lean) checks the
  loads and shifts against the individual bit reads. The execution
  proof uses the fill contract for initialization.
  For a fitting payload and successful nonempty header,
  [`zstdDirectFirstCommand`](CheckSailImage.lean) compares the
  first [reference step](RegScript/Zstd/Sequence/First.lean) with
  the image through its resident distance guard. Step failure or
  an inaccessible match source returns zero. Otherwise the machine
  is ready to copy with the reference lengths, distance, next indices,
  remaining bits and repeat history. The [postcondition](sail/Zstd/Sequence/CopyState.lean)
  also requires the saved literal and output descriptors and the
  live FSE tables. See the [case breakdown](sail/README.md#what-does-the-first-command-proof-cover).
* [`zstdResidentABI`](CheckSailImage.lean) proves the full public
  `z16_decode` return for every literal kind and arbitrary input.
  [Pointer and capacity checks](sail/Zstd/Resident/Guard.lean)
  require only the outer stack frames. For calls that pass them,
  `ResidentMemory` requires mapped, separate buffers, a 9,216-byte
  workspace, stack and linked constants. [Prefix rejection](sail/Zstd/Resident/Reject.lean)
  includes mismatched lengths, empty payloads and noncanonical
  encodings. The proof checks the return value and preserved
  registers against [`residentABI`](RegScript/ZstdABI.lean).
  On success it checks all output bytes. Earlier writes can
  remain visible on failure.
  The [wire proof](RegScript/Zstd/Sequence/Coded.lean) relates
  eager decoding to per-command requests, including a failed
  drain. The [linked proof](sail/README.md#what-does-the-resident-abi-proof-cover)
  checks both compiled Huffman loops.
  The public theorem includes execution of `memset` and disjoint
  `memcpy` wherever the decoder calls them.
* [`zstdSizeABI`](CheckSailImage.lean) checks the public
  [length query](sail/Zstd/Paged/Size.lean) for resident and P2
  inputs. It requires no host calls.
* [`zstdPagedABI`](CheckSailImage.lean) checks `z16_decode_p2`.
  On success the [result](sail/Zstd/Paged/ABI.lean) specifies the
  entire slot buffer, including bytes untouched by the decode, and
  every offset and byte delivered to an enabled visitor. On failure
  the caller must discard provisional callbacks and buffer contents.
* [`zstdPlanABI`](CheckSailImage.lean) checks `z16_plan` through
  return without a visitor. On success every two-byte table entry
  equals the [last use](RegScript/ZstdPlan.lean) derived from the
  wire sequence trace. This covers references during decoding.
  Execution-time page reads have their own [checks](RegScript/Scheduled.lean).

Both P2 proofs instantiate the [outer decoder](sail/Zstd/Paged/DecodeWire.lean)
with `Paged.compressedBlocks`. It discharges the [compressed-block
contract](sail/Zstd/Paged/HeaderExecute.lean), including entropy state
reused across blocks, the [sequence loop](sail/Zstd/Paged/Loop.lean)
and both [copy paths](sail/Zstd/Paged/Route.lean).
The [memory conditions](sail/Zstd/Paged/ABIEntry.lean) depend on the
guards that pass. They include workspace, stack and disjoint buffers.
At the [public P2 entry](CheckSailImage.lean), any nonnull visitor
must start beyond the linked image, at `0x400b4` or higher.
The [visitor contract](sail/Zstd/Paged/Visits.lean) requires the host
to return with the mapped domain unchanged. This includes any mapped
scratch below the callback's stack pointer. The proof checks the
arguments and snapshots at the call. It assumes the host's return
effects and does not verify the callback implementation.

[ReleaseImage](sail/ReleaseImage.lean) imports the image, entry, reader
and decoder proofs. [CheckSailImage.lean](CheckSailImage.lean) compares
them with the Lake release. CI also checks the full verifier execution
proofs below on that same image.

### Public verifier execution

These are existence theorems. Given the initial CPU, mapped RAM and
stated host contracts, [`Input.Execution`](sail/InputExecution.lean)
records Sail runs over `Libc.linked`. Only authentication, service
callbacks, allocation and `free` can interrupt them. Authentication
and installed service callbacks must target [addresses beyond the
image](sail/Libc/Fetch.lean). The last CPU returns to the caller
with the expected observable results.
With 520-byte registers and a complete service table the proofs
cover arbitrary program bytes, including failed scans,
early SUCCESS and all opcode families. They do not verify arbitrary
host implementations or external storage providers.

For admissible inputs the [resident layout](sail/InputDebitLayout.lean)
includes a mapped eight-byte null pointer at byte 72 of the verifier
table. The [scan](sail/WalkExecRun.lean) preserves both the table address
and the pointer. [New bank storage](sail/InputStorage.lean) must miss
that slot even when no service callbacks are installed. The
[entry proof](sail/WalkExecFirst.lean) follows the loads after cursor
initialization. The driver keeps the null value in saved register `s3`.

#### What does the caller provide?

* [`ServiceInput`](sail/InputServiceInput.lean) includes the
  [88-byte table](sail/InputServiceTable.lean), a SHA256 function
  agreeing with `Hash.sha256` and readable transaction values. The
  verifier uses the caller's user pointer, transaction version, lock
  time and sequence. Authentication uses offset 24. SIGHASH, digest,
  optional CHAIN, domain validation and Schnorr use offsets 32, 40,
  48, 56 and 64. The transaction callback occupies offset 80.
* [`Link.Transaction.value`](sail/Link/Transaction.lean) ties each
  reply to `Extensions.TxGet.Context`. Direct fields use index zero.
  Indexed fields use the unsigned operand. The private selector
  `0x100` returns the concatenated sibling hashes for `LOADPATH` and
  cannot be encoded as a `TXGET` field. Missing fields
  return failure. A successful reply writes a pointer and length to
  the 16-byte descriptor. [`TransactionData`](sail/WalkExecAllTransactionData.lean)
  keeps the borrowed bytes readable across instruction boundaries.
  `ServicePCs.valueAt` supplies their addresses. The backing must
  avoid the stack, mutable workspace and allocated bank storage. Pooled
  initialization also requires separation from the optional receipt.
* The host supplies the authenticated path lookup for each transaction
  input. The linked theorem uses it for leaf hashes and sibling paths
  of indexed inputs. [Transaction verification](RegScript/ScheduledActivePool.lean)
  separately constructs the lookup from the selected witnesses and
  checks settlement across inputs. The Sail theorem concerns one
  selected input.

#### What do the entry proofs establish?

* [`Standalone.execute`](CheckSailStandalone.lean) starts at `rs_verify`
  with a [backed direct witness](sail/InputStandaloneSelect.lean) of
  three or four spans. It checks the caller's return PC, preserved
  registers, verdict and all five words of a requested receipt against
  the [imported wrapper and active physical body](RegScript/CSource/Public/Active.lean).
  The witness carries the program directly. The linked verifier checks
  sizes, annex and control, then asks the host to authenticate. On
  approval it [reserves the budget](sail/InputReserveRun.lean) and
  checks the entry debit. Rejection zeroes the requested receipt.
  The theorem requires the direct ABI, service table, resident layout
  for admissible inputs and fresh storage for a reached allocation.
  The source comparison assumes an available workspace and successful
  finalization. There is no caller balance for this entry.

* [`pooled_after_deque`](CheckSailRelease.lean) checks the linked
  [input suffix](sail/InputFinish.lean) and [pooled return](sail/InputPublic.lean).
  It takes the deque verdict and its conditional receipt after `free`,
  zero initial activity counters, the [two caller frames](sail/InputPooled.lean)
  and a [resident workspace](sail/InputWorkspace.lean) with no external
  provider. A failed deque or workspace check returns
  false and zeroes the balance. Success publishes the balance and all
  requested fields.
* [`pooled_sources`](CheckSailRelease.lean) also covers preflight
  rejection and [early SUCCESS](sail/WalkExecEarlyResult.lean).
  The latter spends the directory fee, preserves the three activity
  counters and ignores any unread stream bytes. Neither path allocates
  backing or calls `free`. When preflight reaches a main, `release_sources`
  supplies the execution result given the main coverage proof. The
  [failure proof](sail/WalkExecFailure.lean) preserves write bounds
  even after a partially charged instruction.
  The [memory proof](sail/WalkExecCallerBytes.lean) recovers the [two caller
  frames](sail/InputCaller.lean) from deque entry on both storage paths.
  Allocated storage must avoid the two outer frames and the public
  output. The host `free` must preserve the spill area, machine receipt,
  public output, live caller bytes and workspace fields used at return.
  A [null allocation](sail/InputAllocation.lean) bypasses `free`
  and returns false with zero balance. The comparison starts after
  authentication and the program debit.
* [`pooled_public`](CheckSailRelease.lean) starts at `rs_verify_pooled`.
  It assumes [caller bounds](sail/InputWitnessEntry.lean), a mapped
  balance, an optional mapped output and [three or four descriptors](sail/InputWitness.lean)
  with nonnull pointers for nonempty items. It checks the [initial
  limits](sail/InputPrefixReject.lean), [witness size and annex](sail/InputWitnessRun.lean),
  control, budget and expansion. Physical size uses the transmitted
  program length passed by the caller. The theorem assumes the
  transport has supplied the decoded program. On admissible inputs
  the [stream bytes](sail/InputStreamPayload.lean) must be mapped
  with an end address representable in 64 bits. Nonempty streams must
  be disjoint from the stack, workspace, balance and optional receipt.
  The [funded path](sail/InputStreamEntry.lean) preserves the actual
  witness pointer, payload and initial cursor.
  On admissible inputs the [callback](sail/InputCallback.lean) gets the
  mapped program, control and annex bytes. Both host replies are covered,
  assuming ABI preservation and unchanged mapped memory. No claim is
  made about the host's choice. [Initialization](sail/InputSetupRun.lean)
  clears the machine with `memset`. The [debit](sail/InputDebitRun.lean)
  supplies the deque inputs or returns failure. The comparison uses
  `PooledEntry.verifyInput` with the observed reply and workspace status.
  Admissible inputs require a resident workspace and the [stack and
  data bounds](sail/InputDebitLayout.lean). With the release service
  table and 520-byte registers there is no instruction restriction.
  The [byte classifier](sail/WalkExecProgramBytes.lean) gives a separate
  sufficient condition for a smaller set of configurations.
  Success publishes all five requested words. Failure zeroes the balance
  and [all 20 output bytes](sail/InputReceiptBytes.lean). The receipt
  must avoid the balance, stack, program, read-only data, tracker
  slot and the whole workspace, including resident bank storage. The workspace end
  pointer must fit in 64 bits. The public layout reserves
  [27,648 bytes below the input frame](sail/WalkExecStackBounds.lean).
  This includes the 22,576-byte deque frame and 5,072 bytes for
  instruction execution. On admissible inputs the bottom of this
  stack must be at or above `0x1cbb0` to protect linked SHA constants.
* [`PooledPublic.execute`](CheckSailRelease.lean) connects the public
  entry CPU to a returning CPU for either authentication reply. It
  constructs [host returns between Sail segments](sail/InputExecution.lean)
  and checks the public observation against `PooledEntry.pooled`.
  A reached allocation needs [fresh mapped storage](sail/InputStorage.lean)
  [separate from the stream, transaction spans and installed table](CheckSailRelease.lean).
  The witness chooses zero contents and leaves RAM unchanged at `free`.
  The allocation and callback implementations remain external.
* [`scheduled_public` and `scheduled_source`](CheckSailRelease.lean)
  quantify over the original witness and budget. Host selection
  failure yields the zero observation. On success `ScheduledExecution`
  gives a connected Sail run with the expected return value, balance
  and optional receipt. It assumes `PooledABI` for a 520-byte resident
  register width. This includes the complete callback table whenever the
  input is admissible and funded, even if authentication later replies
  false. The theorem constructs the execution given the layout.
  The caller must supply the layout and fresh backing for any reached
  allocation. [`scheduled_public`](CheckSailRelease.lean) uses
  [`Scheduled.active`](RegScript/ScheduledActive.lean).
  [`scheduled_source`](CheckSailRelease.lean) uses
  [`CSource.Public.activeScheduled`](RegScript/CSource/Public/Active.lean)
  with arbitrary initial decoder memory and an
  [available workspace](RegScript/CSourceDeclaredWorkspace.lean).
  [Selection and decoding](RegScript/ZstdTransport.lean) run on the
  host. For P2 the [reply](RegScript/ExecutionActive.lean) includes
  a modeled execution with read checks. Either a body failure or a
  rejected read can therefore stop the linked verifier at its callback.
  The linked proof covers the verifier's execution with that reply.
  Native decoder execution and the host's own implementation of
  authentication and read checks require separate validation.
* The [control classifier](sail/WalkExecControlBytes.lean) checks IF,
  REPEAT and VERIFY. [SourceRange](sail/WalkExecSourceRange.lean) covers
  successful executions and failed tests, using the initial register
  and bank values. The active spelling of MOVE is a single unframed
  scalar JOIN. The retired policy selector ends scanning with SUCCESS.
* The [grouped ALU scanner](sail/WalkAluScan.lean) reads both fields
  before deciding whether a group is assigned. The [linked table
  check](sail/VerifierAluTable.lean) compares all 996 assigned entries
  with the generated selector groups. The [local reader](sail/WalkAluDescriptor.lean)
  feeds the decoded selectors to the policy handler. On return the
  [walker](sail/WalkExecAllAluReturn.lean) resumes after the original
  fields. Invalid Boolean selectors fail only on execution.
* [Full-state replay](sail/WalkExecAllRelease.lean) supplies
  the linked steps for every scanned opcode, including routine bodies.
  [`SupportedMain.ofServices`](CheckSailRelease.lean) discharges the
  program coverage premise for any program and budget at cell width 520
  with a service table. Memory layout and service contracts still apply.
  The optional external hash-cell backend has a different layout and
  falls outside this theorem. The [execution stack bound](sail/WalkExecStackBounds.lean)
  reserves 5,072 bytes below the 22,576-byte deque frame. It budgets
  112 bytes for the walker, 3,904 for `rs_extension`, 272 for TAPBRANCH,
  288 for SHA256 resume, 432 for update and 64 for nested writes.
  [Main induction](sail/WalkExecAllRange.lean) covers every scanned
  frame and [linked control](sail/WalkExecAllHandlers.lean) supplies
  IF and REPEAT entry and return. The [register writer](sail/WalkExecAllWriteRegister.lean)
  supports borrowed inputs, including bank values. Destination
  15 [pushes onto bank zero](sail/WalkExecAllPushRun.lean). The proof
  checks capacity and width, preserves the borrowed bytes across the
  length store, and [rebuilds the bank view](sail/WalkExecAllPushBanks.lean)
  after the copy and count update. This includes the implicit queue
  with a separate length table. [Inline literals](sail/WalkExecAllLiteralBody.lean)
  and [string constants](sail/WalkExecAllStringBody.lean) use the same
  bank path or write to a resident register. `specialBytes.release`
  checks the linked table against all seven release values.
  [NOT](sail/WalkExecAllNot.lean) uses the same writer. Its eight-byte
  result lies on the caller’s stack. The [source bounds](sail/WalkExecAllValueWriter.lean)
  protect those bytes during the register spill or bank length update.
  [SIZE](sail/WalkExecAllSize.lean) writes the length of a resolved
  operand or the decoded program length for selector 15. The public
  path derives the latter from [machine setup](sail/InputSetup.lean)
  and [preserves it through admission](sail/InputDebitRun.lean). It requires no extra host reply.
  [EQUAL, BOOLAND and BOOLOR](sail/WalkExecAllPair.lean) resolve both
  operands before computing the result. [The two spans](sail/WalkExecAllPairRead.lean)
  can alias. The [Boolean loops](sail/ExecPolicyPairShort.lean) may skip
  scanning the second value. Only EQUAL charges for length. It uses the
  [comparison contract](sail/Link/Compare.lean) for nonempty values of
  equal length. The [writer](sail/WalkExecAllPairWrite.lean) accepts
  every return satisfying that contract.
  [XOR, AND, OR, INVERT and BYTEREV](sail/WalkExecAllByte.lean)
  derive the 520-byte bound from the live cells. The linked loops
  [construct the output in the frame](sail/ExecPolicyBytePrefix.lean)
  before calling the same writer. Binary operations combine the common
  prefix and use the memory routines to copy or clear a nonempty suffix.
  As with NOT and the Boolean pair, dispatch covers this work. The
  scanner supplies exactly one or two selectors.
  [ADD, SUB, NUMEQUAL and LT](sail/WalkExecAllArith.lean) use the
  [numeric reader](sail/ExecPolicyNumber.lean) twice. The second
  [jump table](sail/ExecPolicyArithResultDispatch.lean) and the
  packed comparison mode are checked against live memory. The two
  [word store orders](sail/ExecPolicyArithResultMemory.lean) produce
  the same little-endian layout.
  [Packed MUL and MULADD](sail/WalkExecAllProduct.lean) check the
  high destination, debit one or two units and convert every input
  before writing. The [intermediate writer state](sail/WalkExecAllWriteState.lean)
  carries the actual register file, banks and RAM into the second
  write. This includes two pushes to bank zero. Failure of either
  write returns through the product epilogue.
  [Packed SLICE](sail/WalkExecAllSlice.lean) covers the short form
  and all three policy kinds. The [two call sites](sail/WalkExecAllSliceRoutes.lean)
  use different links and positions. The shared handler checks widths,
  ordinal availability, budget and source bounds. PROGRAM borrows from
  the full decoded leaf. Scalar results use a 255-byte stack buffer.
  The [bit loop](sail/ExecSliceBits.lean) proves the second source
  byte is available whenever a field straddles a byte boundary.
  [READ](sail/WalkExecAllRead.lean) passes a nonempty witness prefix
  to the writer. Its [cursor proof](sail/WalkExecAllReadMemory.lean)
  keeps the unread suffix available at every later instruction.
  [ARG](sail/WalkExecAllArg.lean) and [LOADCOMPACT](sail/WalkExecAllLoadCompact.lean)
  use the [linked CompactSize reader](sail/VerifierStreamCompact.lean)
  on that suffix. [LOAD32](sail/WalkExecAllLoad32.lean) reads four
  bytes backwards after charging. The [shared writer](sail/WalkExecAllStreamWrite.lean)
  preserves the charged state and the exact remaining stream. These
  three proofs reuse the existing stream separation assumptions.
  [PACKCOMPACT](sail/WalkExecAllPackCompact.lean), [PACK](sail/WalkExecAllPackCompactWord.lean)
  and [UNPACK](sail/WalkExecAllUnpack.lean) use the linked word
  conversions. For signed inputs, the [script number reader](sail/VerifierExecPolicyScriptDecode.lean)
  proves the value and range checks. The [writer](sail/VerifierExecPolicyScriptEncode.lean)
  re-encodes that value into a nine-byte scratch area. UNPACK checks
  the length and uses the existing `memcmp` contract for nonempty
  inputs of matching length. Neither helper assumes canonical input.
  [JOIN_BITS](sail/WalkExecAllJoinBits.lean) follows both operand
  lookups, including overlapping spans. The [word combination](sail/ExecJoinBitsShift.lean)
  checks both inputs against the shift, including the case of 64.
  The three high bits select a width from one to eight bytes.
  The [integer writer](sail/ExecWriteUint.lean) checks that the result
  fits that width and passes the big-endian bytes to the cell writer.
  [JOIN](sail/WalkExecAllJoinBody.lean) reads the count and proves
  [both segment fees](sail/WalkExecAllSegmentDecode.lean) for every
  scanned selector list. A plural selector pops a suffix from bank
  zero. The [loop invariant](sail/WalkExecAllSegmentLoop.lean) keeps
  those bytes readable while later selectors see the shorter bank.
  The [copy and write proof](sail/WalkExecAllJoin.lean) checks the
  combined length and charges for the output before writing it.
  [DIGITS](sail/WalkExecAllDigitsBody.lean) resolves the packed selector
  and charges for the field count. The [extraction loop](sail/ExecDigitsBits.lean)
  covers all widths and alignments, including a final field ending
  exactly at the source boundary. It writes one byte per field.
  [REDUCE](sail/WalkExecAllReduction.lean) reaches
  [`reduce_bytes`](../interpreter/values.c#L145-L159) through the
  [base switch](../interpreter/values.c#L226-L227). The public proof
  compares it with `ReleaseMachine.reduceBytes`.
  Each of the six [ROM targets](sail/VerifierExecReductionRead.lean)
  reaches a [checked loop](sail/ExecReductionLoop.lean). The kernel
  checks [the Hamming bit count](sail/ExecReductionHamming.lean)
  on the full byte range. Nonzero addresses for resolved sources
  distinguish vector reads from a repeated byte. For L1 the
  [broadcast proof](sail/ExecReductionL1Fill.lean) checks the call to
  the linked memory library and preserves the input across the
  sixteen-byte fill. The [group and tail proofs](sail/ExecReductionL1Run.lean)
  use both orders of the [word accumulator update](sail/ExecReductionDistance.lean).
  [VERIFY_EQUAL](sail/WalkExecAllVerifyEqual.lean) checks a register
  against a selector or an inline literal. The two source spans may
  overlap. Equal positive lengths use the same [comparison contract](sail/Link/Compare.lean)
  as EQUAL. Success preserves the cells after charging for the longer span.
  The [four timelocks](sail/WalkExecAllTimelock.lean) share the
  [canonical amount decoder](sail/ExecPolicyTimelockAmount.lean).
  The caller supplies the low 32 bits of the version, lock time and
  sequence in the verifier table. The [linked comparisons](sail/ExecPolicyTimelockCheck.lean)
  check the absolute threshold or the relative delay and clock bit.
  [SHA256STREAM](sail/WalkExecAllShaRelease.lean) handles ordinary
  hashing from the implicit IV and updates or finalization from an
  encoded state. The [charge proof](sail/WalkExecAllShaCharge.lean)
  accounts for expanded spans, pending bytes and padding. Implicit-IV
  finalization [calls the digest service](sail/WalkExecAllShaDigest.lean).
  The [resume proof](sail/WalkExecAllShaResume.lean) follows the
  linked [compression](sail/ExecShaCompress.lean) and
  [padding](sail/ExecShaResumePadding.lean) instructions.
  [SPECSTR](sail/WalkExecAllInitialState.lean) also supplies the IV
  and six tagged starting states. The [framing rule](RegScript/Extensions/StreamingSha.lean)
  prepends an eight-byte little-endian length to each expanded element
  of a framed JOIN or SHA256STREAM, including an empty element.
  SHA256STREAM requires a cumulative count below 2⁶¹ bytes.
  [CHAIN](sail/WalkExecAllChainBody.lean) resolves the
  [seed or witness bytes](sail/WalkExecAllChainSeed.lean) and
  [digit or ordinal-indexed byte](sail/WalkExecAllChainDigit.lean)
  before any prefix pop. It bounds each round's preimage at 1,024
  bytes.
  A zero-length interval charges setup and uses the original seed.
  With a null accelerator slot, [the linked loop](sail/ExecHashRoundsRun.lean)
  refines `VM.chainRounds` by induction, assuming one SHA256 reply per
  attempted round. With a non-null slot, the host must implement
  the same function. Both paths check failure before updating the
  counters or writing the result.
  [SIGHASH](sail/WalkExecAllSighashBody.lean) reads the position bit
  from its operand. The [position proof](sail/ExecSighashSite.lean)
  derives the instruction's byte offset from the original program base
  or uses `UINT32_MAX` when the bit is clear. The [cache invariant](sail/WalkExecAllSighashCache.lean)
  tracks the position at machine offset 88, the mask at 92 and seven
  32-byte digests starting at 93. A miss invokes the callback at
  service table offset 32 for that position and flag.
  [PATH](sail/WalkExecAllPathBody.lean) covers both node sources,
  an optional leaf and every encoded depth. The [level induction](sail/ExecHashPathRun.lean)
  reconstructs the ordered input spans on each iteration and
  uses the digest service. The separate TAPBRANCH route
  [orders each pair](sail/ExecTapSort.lean) using the signed
  [difference at the first mismatch](sail/Link/Compare.lean) and
  [hashes the pair](sail/ExecTapHash.lean) with the
  [linked tagged state](sail/VerifierExecTapConstants.lean).
  It consumes the requested oldest 32-byte siblings from the bank.
* [TXGET](sail/WalkExecAllTxGetBody.lean) and
  [LOADPATH](sail/WalkExecAllLoadPathBody.lean) use the transaction
  callback. The dispatch tick covers TXGET, which checks the 520-byte
  cell limit before writing. LOADPATH charges four additional ticks
  per sibling and requires a fixed 32-byte bank with capacity at
  least 128. It replaces the live range from slot zero, including
  when the path is empty. [TRIM](sail/WalkExecAllTrimBody.lean)
  removes a prefix and suffix or explicitly clears the bank. It
  changes the live range without erasing bytes in dead slots.
* [Bank dispatch](sail/WalkExecAllBankStep.lean) covers all eight operations.
  The [release model](sail/WalkExecAllBankModel.lean) relates each kind
  and bank ID to the live deque. [Age decoding](sail/WalkExecAllBankIndexed.lean)
  includes ordinal, register, immediate and cursor operands. The
  [bank route](sail/WalkExecPackedDispatch.lean) starts 450 instructions
  into `rs_walk_step` and resumes at offset 525. The [cursor path](sail/WalkExecAllBankCursor.lean)
  runs inside `rs_deque_op`. It uses the bank binding validated during
  preflight and writes the new 32-bit age on success. BREAD and BWRITE
  check the live count before accessing the slot. WRITE on a full
  deque [replaces the oldest entry](sail/WalkExecAllBankPush.lean).
  This proof carries the updated physical ring through the next step.
* [Call replay](sail/WalkExecAllCallBody.lean) uses the scanned arity and
  mask and checks the extra BATCH debit. The [argument loop](sail/WalkExecAllArgBankLoop.lean)
  handles mixed literals and bank references. It tracks each cursor
  update, including the case where a later load fails. The [return
  path](sail/WalkExecAllFirstReturn.lean) recovers protected registers,
  and the [batch proof](sail/WalkExecAllBatchReplay.lean) repeats to
  the terminator.
* [Depth induction](sail/WalkExecAllRoutineSteps.lean) proves
  [`RoutineBody`](sail/WalkExecAllRoutineBody.lean). A successful
  admission reduces the difference between directory size and the
  number of suspended callers. [Routine entry](sail/WalkExecAllRoutineScope.lean)
  reuses the linked steps with the caller's saved reader, register
  mask and [inherited control depth](sail/WalkExecAllInherited.lean).
  It derives the instruction origin from the selected directory row.
  The end of the range reaches the driver's return test. A failed
  instruction follows the linked cleanup path.
* [Service steps](sail/WalkExecAllServiceRelease.lean) cover the
  digest, chain, sighash, domain and signature callbacks at cell width 520. The
  [release comparison](CheckSailRelease.lean) supplies the same
  `host.context`, `host.domain` and `host.schnorr` as the interpreter. The caller
  supplies mapped table slots and external entry points. Service
  replay requires the stack pointer to be a multiple of eight.
  This [alignment](sail/ExecHashPathLevel.lean) makes the compiled
  PATH height address equal to the counter base plus the byte offset. The
  [digest entry](sail/InputServiceTable.lean) is at offset 40.
  Its [contract](sail/Link/Digest.lean) requires readable descriptors
  and borrowed payloads, and limits writes to a separate 32-byte
  output. A successful reply must equal the interpreter context's
  SHA256 of the concatenated spans. The backend is trusted.
  The [ABI proof](sail/Link/ServiceCall.lean) requires the actual spans,
  curve record, context and stack argument. The host decides the
  verdict. A signature call may change only the output byte. On
  success that byte must equal the verdict, including false. On
  failure the verifier skips the byte. Both continuations quantify
  over every allowed return. The [instruction boundary](sail/WalkExecAllState.lean)
  relates the active curve to the release state and protects its
  descriptor. [Service access](sail/WalkExecAllServiceInitial.lean)
  recovers the original callback slots from that boundary.
  [Range replay](sail/WalkExecAllRange.lean) and
  [pooled execution](sail/InputExecution.lean) now carry one fixed
  host from entry to return. The 520-byte cell proof uses the
  [original table](sail/InputServiceTable.lean) across initialization
  and either bank placement. LOADCURVE and BIP340SCHNORRVERIFY are proved
  under this contract. The byte checker can still use memory-only
  execution. The host's implementations remain outside the proof.
* [Reader proofs](sail/Readers.lean) compare restricted Clang imports
  with Sail for byte, span, ULEB and [CompactSize](sail/Readers/Compact.lean)
  reads. [Embedding](sail/VerifierLeaf.lean) checks all four bodies
  in the full link, including the relocated branches.
* [Packed batch dispatch](sail/VerifierBatch.lean) consumes a routine
  ID, distinguishes continuation termination from an initial `ff`,
  and either returns or reaches the first descriptor load. The
  [input relation](sail/BatchId.lean) describes the live reader,
  mapped memory, continuation flag and disjoint fields it requires.
  [Function entry](sail/BatchEntry.lean) establishes the frame for
  `0x5c`, `0x5d` and an allowed `0x5e`. The [RESTORE guard](sail/BatchGuard.lean)
  proves early return on a definition or active call, without an
  ID read. [Parser agreement](sail/BatchParser.lean) relates
  the result to the release batch parser at the ID boundary, given
  the arity table length. [Scan](sail/BatchScan.lean) and
  [execution](sail/BatchExecute.lean) follow the selected descriptor
  through the arity branch under the stated field and separation
  assumptions. Execution includes the one-unit BATCH debit, its
  early return on exhaustion, the dispatch increment and the RESTORE
  mask store. The debit agrees with the imported C helper.
  [Argument word reads](sail/BatchPair.lean) cover either failure
  return. [Literal handling](sail/BatchLiteral.lean) covers the
  length guard, truncation and borrowing. [Bank arguments](sail/BatchBank.lean)
  in scan mode use a null age pointer. The proof assumes that the
  cursor count agrees with the release parser's bank list length,
  is at most 255 and has a mapped binding byte per slot. Only the
  count affects scan acceptance. The binding byte goes to scratch.
  The [scan loop](sail/BatchRecord.lean) reaches the definition-order
  check with the same unread suffix as a successful argument parse.
  [Definition order](sail/BatchOrder.lean) compares the loaded
  addresses and reaches the next ID or returns the corresponding
  status through the saved caller. [`batch_scan_headers`](sail/VerifierBatch.lean)
  connects [all three scan headers](sail/BatchHeader.lean) to
  `ReleaseControl.frame` from `rs_batch_visit` entry, after the header read.
  It derives the marker comparison from a
  [loaded directory](sail/BatchDirectory.lean).
  The caller must establish the common relocation base, field
  layout, table lengths and zero call depth for top-level RESTORE.
  [`batch_scan_total`](sail/VerifierBatch.lean) proves the
  [return status for all inputs](sail/BatchTotal.lean) to a fresh
  `0x5d` scan under those assumptions. The statuses are 0 on
  rejection, 1 for a terminated nonempty list and 2 for a marker.
  Only the frame and cursor can change. [The successful list
  theorem](sail/BatchList.lean) also gives the exact unread suffix
  and an instruction bound. The [execution loop](sail/WalkExecAllArgBankLoop.lean)
  proves age updates and value writes under the live cell invariant.
* [`walk_scan`](sail/VerifierWalkEntry.lean) binds the [scan proof](sail/WalkScan.lean)
  to the linked `rs_walk_step` entry for those three headers. It proves
  the status at the caller and the exact unread suffix on WALK_MORE.
  The linked code computes the jump-table slot. The caller supplies
  [the mapped data section](sail/Link/Rodata.lean) and protects that
  slot from spills and cursor writes. Lean checks its value against
  the link. The directory and binding conditions apply after the
  seven stack saves and header increment, defined directly on input
  memory. Changes are confined to the [4,016 bytes of scan stack
  space](sail/WalkFrame.lean) and the reader position.
* [Header dispatch](sail/WalkPacked.lean) uses the same fourteen
  [linked table entries](sail/WalkDispatch.lean) for scan and execution.
  Scan skips the [execution debit](sail/WalkDebit.lean). Execution
  checks the balance before dispatch, so an empty budget rejects even
  a header that signals immediate success. A funded step charges one
  unit and increments the dispatch counter. The table must survive the
  stack saves, position increment and debit stores, and the debit stores
  must preserve the saved registers. The proof checks release frame
  agreement for immediate success and identifies the first handler
  for the other headers.
* [The linked base scanner](sail/BaseScan.lean) checks all sixteen
  families against the imported C switch, including the fixed-width
  array, zero-width mask, byte calls and span bounds. From `rs_walk_step`
  entry the [operand proof](sail/WalkOperands.lean) covers the base
  families and immediate markers. The [active extension routes](sail/WalkExtendedScan.lean)
  check the additional frame lengths and selector assignments.
  The [family D reader](sail/WalkUnaryRoute.lean) selects SIGHASH,
  SPECSTR, TXGET or a unary operation. TXGET selectors `46–4c` consume
  an index. Selectors `40–45` and `4d–4e` take none. Selector `4f`
  ends the scan with SUCCESS. An assigned field still has to resolve
  at execution time if reached.
  The walker uses [the first](sail/WalkDispatch.lean) and [the second](sail/WalkOperandSwitch.lean)
  linked jump tables. Preflight assumes a matching valid scan state,
  the release physical reader, an active wire range, mapped constants
  and separation from stack and cursor writes.
  [Short SLICE](sail/WalkSliceScan.lean) additionally requires
  non-null program data to read through the [borrowed span](sail/WalkBorrow.lean).
  Its output lies in the walker scratch area. Only the framing
  decision and remaining input are exposed to preflight.
  [A continuing step](sail/WalkOperand.lean) recovers the exact
  next reader and stack. The memory bound allows changes to 4,016
  bytes of stack and the reader position, including on failure.
  [Packed constants](sail/WalkConstantScan.lean) have the same
  preflight contract. Literals use CompactSize. SPECSTR uses the
  low nibble of the family D selector. The scanner checks the field
  without resolving a constant value. These scans do not evaluate operands or run `rs_base_op`.
* [The linked policy scanner](sail/PolicyScan.lean) covers all
  selector bytes from callee entry through return, given the mapped
  inputs and protected jump table. It uses the [release formats](RegScript/CSourceReleaseFrame.lean)
  for the five word operations. [The call sites](sail/WalkPolicyCall.lean)
  check the arguments and status handling. [Packed effects](sail/WalkEffectScan.lean)
  additionally connect the two guards, reserved mask and byte table
  to a preflight step. The [common frame proof](RegScript/CSource/Header/EffectFrame.lean)
  accounts for the implicit selector.
* [Packed POLICY preflight](sail/WalkPolicyScan.lean) starts at
  `rs_walk_step` and covers every selector, including a missing byte.
  [Long slices](sail/WalkLongScan.lean) require non-null program
  data. The caller supplies a non-null deque pointer, its cursor
  count of at most 255 and [mapped bank bytes](sail/WalkBankCursor.lean)
  matching the directory. These fields must survive stack and reader
  writes. The [cursor check](sail/WalkBankLookup.lean) compares the
  selected bank before returning. Scan mode bypasses the age arena.
  This obligation covers one framing step. Constructing the directory
  and executing the selected operation are separate proof obligations.
* [`deque_preflight`](sail/VerifierDequeMain.lean) starts at the
  linked `run_deque_program` entry. [Caller premises](sail/WalkDequeInput.lean)
  cover register values, stack space, the disjoint 352-byte machine, workspace
  pointer, meter, program and constant bytes. [Initialization](sail/WalkDequeInitial.lean)
  supplies the saved frame, initial reader and empty counts. The
  [declared bank loop](sail/WalkExplicitRun.lean) proves the early
  cursor check, the division guard and the memory state needed
  by descriptor parsing. [The composed proof](sail/WalkDequePreflight.lean)
  reaches a Boolean return or the start of execution. At the latter
  boundary the [live directory](sail/WalkRuntimeDirectory.lean)
  retains the original bytes and addresses, bank records, spans,
  cursor bindings and return masks.
* [`deque_arena`](sail/VerifierDequeMain.lean) also requires a
  [workspace](sail/WalkArenaWorkspace.lean) separate from the stack
  and machine. The [workspace layout](sail/WalkRegisterState.lean)
  reserves 3,080 bytes before the 15 register cells and resident slots.
  The proof checks the register-length clear, the [capacity calculation](sail/WalkArenaCapacity.lean)
  and the [choice](sail/WalkArenaSelect.lean) between resident storage,
  malloc and calloc. [`deque_allocate`](sail/VerifierDequeMain.lean)
  checks both allocator continuations including the error store and
  caller return on failure. The [host model](sail/WalkArenaAllocation.lean)
  allows any 64-bit return and arbitrary malloc contents. It requires
  calloc to clear the allocated bytes. A [finite map witness](sail/Link/Host.lean)
  realizes the return on the existing mapped domain. Before using
  new storage the caller must establish mapping, address bounds and
  freshness. [Spill preservation](sail/WalkArenaStorage.lean) uses
  separation from the stack. Allocator internals remain trusted.
* [`deque_main`](sail/VerifierDequeMain.lean) runs through the cursor
  clear and [execution entry](sail/WalkExecRun.lean). The caller supplies
  the separation needed for a successful allocation. The
  [release comparison](CheckSailRelease.lean) uses the actual
  `Extensions.run ctx` and covers Boolean returns from preflight,
  empty main and a first instruction whose dispatch debit fails.
  It requires the length and position fields to describe the remaining
  stream. [Completion](sail/WalkExecStream.lean) compares both fields.
  [Cleanup](sail/WalkExecFree.lean) checks the imported free target and
  owner and resumes for ABI-compliant returns preserving the spill area.
  The postcondition covers the Boolean and caller registers. It leaves
  the contents of released storage unconstrained and distinguishes
  allocation failure. The public theorem above adds funded execution
  and full receipts. See the
  [check commands](sail/README.md#how-far-does-execution-agree-with-the-release-interpreter).
* The [linked group dispatch](sail/VerifierMarkerDispatch.lean) sends
  `5a` and `5b` to SUCCESS without reading an operand. The
  [control classifier](sail/WalkExecControlBytes.lean) excludes both
  bytes from the paid range witnesses.
  The walker and [policy frame](sail/WalkExecEffectMemory.lean)
  use 752 bytes below the deque before any nested call.
* [`release_metered`](CheckSailRelease.lean) handles four nested
  REPEAT and 32 nested IF frames. It assumes
  a zero initial outer ordinal. The [linked execution](sail/WalkExecMeteredRange.lean)
  tracks saved ranges, ordinal bytes, the active flag in live loops,
  work and dispatch counts. [Release replay](sail/WalkExecMeteredReplay.lean)
  sums the costs of the selected arms separately on each visit,
  including exhaustion partway through a body. The final comparison
  covers the return bit.
* The [IF proof](sail/WalkExecBranchRun.lean) requires a defined
  condition from a literal, a zero span or a live ordinal. It
  [checks the source routine and constant data](sail/VerifierTruth.lean)
  against the linked image. The unselected arm must pass preflight
  but needs no execution witness for that visit. Either arm can be
  empty. REPEAT bodies must be nonempty. Executed calls, register
  and bank conditions and failed source reads remain outside
  `release_metered`.
* [Register IF](sail/WalkExecBranchRegister.lean) resolves the
  selector from a [matching register view](sail/SourceRegisterView.lean)
  with a representable register area end pointer. Clean values must fit
  their resident cells. Oversized values would require an external fetch.
  [All IF selectors](sail/WalkExecBranchSource.lean) have a single-dispatch
  comparison with `ReleaseReplay.enter` under the release effect laws
  and matching counters. The [source proof](sail/SourceRead.lean)
  covers every selector byte and [all three bank layouts](sail/SourceSlotRead.lean).
  In addition to the register assumptions, it requires the loop flag
  to be clear outside loops and a [bank view](sail/WalkExecBankView.lean)
  valid after range writes for an output pair in scratch.
  This relates the live descriptor count, cursor, pointers, lengths
  and payloads to the current release values. It places no content
  requirement on dead slots. The proof carries both views through
  a successful branch and follows missing values to cleanup.
* [`release_sources`](CheckSailRelease.lean) starts at deque entry
  given a successful preflight decision. For a funded main it accepts
  either full-state replay at width 520 with services or a proof of
  `SourceRange`. The latter covers IF,
  REPEAT and VERIFY, including missing or invalid conditions and
  zero-width loops. The [program check](sail/WalkExecProgramBytes.lean) examines
  each body once. Its [soundness proof](sail/WalkExecSourceCompose.lean)
  covers the possible branch outcomes and loop ordinals.
  [VERIFY](sail/WalkExecVerifyInstruction.lean)
  checks the shared operand reader and truth test. The handler leaves
  the post-dispatch balance unchanged. The proof derives the
  [initial rows](sail/WalkExecBankRows.lean) from preflight
  and the bank plan, including the implicit empty queue. The
  [allocator contract](sail/WalkExecBankAllocate.lean) requires
  fresh space disjoint from workspace, stack, machine, constants
  and program. Initially live arrays need mapped zeroed bytes
  with a representable end pointer. Both those arrays and the
  workspace must avoid the 5,072 bytes of execution scratch. The
  workspace end pointer must fit. The initial ordinal and loop flag at
  machine offsets 64 and 65 are zero. The proof compares the Boolean
  result and, on success, [five machine words](sail/WalkExecResultWords.lean).
  For the receipt comparison the host must preserve those 20 bytes
  across `free` as well as the saved registers. A null allocation
  remains a separate failure path.
* [`deque_launch` and `deque_dispatch`](sail/VerifierBankLayout.lean)
  check the initialized execution state and first funded jump. Launch
  requires the original machine program base to match the caller's
  wire. The workspace and fresh allocations must be disjoint from
  the program and constant image.
* [`deque_resume`](sail/VerifierBankLayout.lean) assumes `WALK_MORE`
  and a [matching driver state](sail/WalkExecDriverState.lean). The
  [stack induction](sail/WalkExecDriveRun.lean) follows consecutive
  returns, checked continuation ID reads, and the next dispatch,
  descriptor lookup or cleanup. The [routine push](sail/BatchInvokeRun.lean)
  starts after argument processing with matching depths and spans.
  [Zero-argument calls](sail/WalkExecNullary.lean) connect a funded
  call header to cleanup or the next driver decision using the intact
  directory and a matching control stack. See [the driver
  transitions](sail/README.md#what-runs-after-a-funded-header).
* [`deque_first_literals`](sail/VerifierFirstCall.lean) composes setup
  and a first funded call with zero or more local literals.
  The [release specialization](CheckSailRelease.lean)
  compares the live register file and remaining work to
  `ReleaseBatch.loadArgs`. This assumes a matching descriptor, a
  successful literal parse, space for the nested writer and values
  that fit the workspace width. It stops at the next driver decision
  or cleanup. [`release_short_call`](CheckSailRelease.lean) goes through
  the caller return if the [computed work cutoff](sail/WalkExecArgCost.lean)
  is at least the starting budget. This includes exact payment for
  the arguments followed by a failed first callee debit. Bank operands
  and external stores remain outside the argument loop.
* The [register writers](sail/VerifierPayment.lean) assume mapped
  fields and a separate stack frame. [ThroughMoves](sail/Link/Move.lean)
  models `memmove` with an input snapshot and checks
  the destination, source, length and return address. The [external
  store](sail/CellWriteExternal.lean) exposes the indirect call and
  resumes conditionally on register and spill preservation. The
  backend's storage semantics remain outside this proof. See [the
  argument boundaries](sail/README.md#how-far-does-a-routine-call-run).
* [ThroughMemory](sail/Link/Memory.lean) composes copies, fills, moves
  and [comparisons](sail/Link/Compare.lean). The slice proof checks
  that `memset` padding fits and that both spans of a nonempty `memcpy`
  are mapped and disjoint. The [move loop](sail/Libc/Move.lean) handles
  overlap for `memmove` by copying from the high end when the
  destination starts at or above the source.
* The [comparison loop](sail/Libc/Compare.lean) leaves RAM unchanged.
  It returns zero for equal ranges or the sign-extended difference
  of the first unequal pair of unsigned bytes. The verifier needs only
  the zero test on equal-length, nonempty ranges. The ranges may alias.
* [ThroughFills](sail/Link/Fill.lean) checks the initial clear and
  cursor fills, including the destination bounds and return address.
  The [fill loop](sail/Libc/Fill.lean) stores the low byte of the
  value at each destination byte. The [default-bank proof](sail/WalkHeaderOutcome.lean)
  can start after the initial fill and run without further memory calls.
* [Header admission](sail/WalkHeaderAdmission.lean) starts with an
  initial reader and an installed deque pointer. It requires the
  [saved frame, initial counts and separate memory regions](sail/WalkHeaderMemory.lean).
  The [decoder](sail/WalkHeaderDecode.lean) compares the linked reads
  with `Compute.readHeader`. The [debit proof](sail/WalkHeaderDebit.lean)
  uses the recovered C debit and models the two 32-bit stores. A
  failed read or debit returns false. For a funded header, the cost
  survives later failures. [`header_preflight`](sail/VerifierDequeMain.lean)
  includes the default bank stores and the rest of preflight when no
  funded header requests explicit banks.
* [Packed preflight](sail/VerifierPreflight.lean) starts after
  [header and bank parsing](sail/WalkDescriptorPlan.lean). The
  [combined theorem](sail/WalkDescriptorScan.lean) assumes matching
  reader state, registers, program, constants and bank data. It
  [decodes the descriptors](sail/WalkDescriptorLeading.lean) and
  [derives the size and signature fields](sail/WalkDescriptorImage.lean).
  A failed [location parse](RegScript/ReleaseLocations.lean) from
  this point [returns false](sail/WalkDescriptorReject.lean) given
  a saved caller frame. On success the [body loop](sail/WalkSpanScan.lean)
  resolves aliases, calls the linked reader for fresh bodies and
  main, and [derives the scanner inputs](sail/WalkDirectoryImage.lean).
  The [failed split](sail/WalkSpanReject.lean) proof requires the
  first size to have passed the descriptor check and the saved
  caller frame. It proves a false return before any body scan.
  [The routine proof](sail/WalkRoutineScan.lean)
  derives both maxima from the same [grammar theorem](RegScript/ReleaseScanDepth.lean)
  as the C proof. [The row induction](sail/WalkDirectoryRun.lean)
  includes alias copies, using the [parser's adjacency property](RegScript/DirectorySpans.lean).
  [The combined result](sail/WalkDirectoryScan.lean) stops before
  execution or at the early status test. Given the saved caller
  frame, [the early path](sail/WalkSpanReturn.lean) proves the
  Boolean return and restored ABI. [Deque execution](CheckSailRelease.lean)
  composes this result with admission, execution and cleanup.
* [The main packed preflight loop](sail/WalkPreflightMain.lean) starts
  at the program pointer and length loads. Given the caller's register
  layout, mapped input, jump tables, stack, reader space and [directory
  fields](sail/WalkPreflightData.lean), it reaches the status branch
  with the [release scanner](RegScript/ReleaseScan.lean) result.
  The proof includes [initialization](sail/WalkPreflightInit.lean),
  [every header and exhausted range](sail/WalkPreflightStep.lean)
  and [the backward branch](sail/WalkPreflightRun.lean). It derives
  the next call's memory premises from the original bytes and bounds
  writes to the reader and stack window. It assumes the directory
  already exists and ends before main execution or early return.
* For a live REPEAT, [preflight](sail/WalkLoopScan.lean) checks
  both scanner transitions, given a valid scan state and the
  release physical reader in packed mode. [Execution](sail/WalkLoopRun.lean)
  checks the shared byte against `Native.Execute.executionStep`.
  Both start at the linked entry and return to the caller, even
  on malformed input. The reader limit must fit in 32 bits.
  The caller supplies a matching control stack, bounded depths,
  memory separation and a mapped outer ordinal byte. Execution
  also requires matching ordinal and work fields and a loop count
  equal to the ordinal stack length. A successful return relates
  the live frame and ordinal arrays, reader, flags and counter
  words to RAM. Failure establishes INVALID. No other VM payload
  or full packed program semantics are projected here.
* For an exhausted reader, [the execution proof](sail/WalkNative.lean)
  matches `Native.Execute.executionStep` and [the scan proof](sail/WalkPreflight.lean)
  matches `Native.Scan.Grammar.step`. These use the actual linked
  stack lookup, visit counter, reader updates and saved return.
  The caller must supply a mapped, separate WalkState with matching
  live fields and bounded depths. Execution also assumes the machine
  ordinal bytes are separate, repeat lengths fit on revisits and
  enclosing ordinals agree when a loop exits. The [projection](sail/WalkMemory.lean)
  relates the live walker fields to RAM. It leaves the rest of the VM
  payload opaque. The scan proof requires no ordinal array contents.

The [decoder entry proofs](#compact-zstd-in-the-release-image) and
the verifier proofs check separate calls. The scheduled theorem
uses the modeled decoder on the host. It does not link the host,
decoder and verifier into one machine execution. The assumption
that read-only data has been loaded at the prescribed address is
separate from checking the instruction words. The model excludes
hardware traps, the MMU, concurrent agents and device accesses.

## Linked RV64 helpers

The helper inventory covers **33 generated functions**, including
15 verifier helpers and 18 compact Zstd functions. These separate
images retain their own host contracts for memory calls. Their
instruction budgets exclude the code in [the RV64 memory library](#linked-rv64-verifier).
A function count gives no estimate of the fraction of execution paths
or code size covered. For the complete entries, see the [public verifier
execution](#public-verifier-execution) and [decoder proofs](#compact-zstd-in-the-release-image)
on the release link.

The [build script](check_rv64.py) compiles the release C at `-O2` for
RV64IM with the LP64 ABI and the portable Zstd path. Each entry is
linked separately at `0x10000` with relaxation disabled. A symbol alias
exposes each internal helper without a wrapper. The linker rejects
extra live sections. Each row of the [original images](RegScript/RVImage.lean),
[additional leaves](RegScript/RVLeaves.lean), [linked callers](RegScript/RVLinkedImages.lean),
[transaction reservation](RegScript/RV/Reserve/Image.lean) and [literal loader](RegScript/RV/Load/Image.lean)
contains one instruction in memory order. The kernel decodes these
bytes during the proof. The build script also checks that the bytes of
the embedded `rs_take`, `rs_byte`, `rs_uleb32` and `read_prefix` callees match their
standalone images. The loader links `read_fse` and `build_fse` directly.

The [release audit](RegScript/RVProofs.lean) imports the five image
files independently of the proofs. For each image it checks the
conclusion of a public `call_*` or `drive_*` theorem. The image must be
the byte argument of the machine under `Trace.matches` or `Trace.reaches`.
Each of the eight callers needs a `linked` proof ending in `Returned`.
The audit separately requires [`transfer_first`](RegScript/RV/Match/Transfer.lean)
to reach `CopyRequest` on the linked `emit_paged_match` image. It checks
the same image in the RAM results for rejection, the first copy,
one complete fragment, a due visitor and a complete live match.
For `drive_match`, `drive_evicted` and `drive_wire` it checks the linked
input to `Pieces` and requires the caller return, replay and last-use
table effect. For `drive_host` it checks the linked input to `serve`,
the wire operation, reported page data, preserved registers and RAM
results. For `drive_native` it checks the connection to the native
copy operation, output state and observed byte stream. For
`drive_callback` it also requires the visitor's byte span.
For `drive_resolve` and `drive_step` it checks the driven `resolve_offset`
image and the resulting three-word history. For `drive_plain` and
`drive_repeated` it checks the literal copier's linked input to `serve`,
return, record loads and relation to `LiteralSource.read` and the appended
bytes. For `drive_coded` it checks the linked image in `Trace.drive`
and the comparison with `LiteralSource.copy`, including the remaining
cursor list and the Huffman table. For `drive_drain` it requires the
series of calls, the reference drain and its output in RAM. It also
requires a [wire comparison](RegScript/RV/Copy/Wire.lean) for each of
the three paths. The audit checks the same request and wire results for
[contiguous emission](RegScript/RV/Emit/Wire.lean) on the separate
`emit_literals` image. For [paged emission](RegScript/RV/Emit/Paged.lean)
it requires the linked image as input to the dispatcher in both
the request and [wire](RegScript/RV/Emit/PagedWire.lean) statements.
It checks for the page state, memory effects, preserved registers,
reported pages and the stopping point on failure. Mentioning the
bytes in a hypothesis is insufficient.
For the literal loader it also requires the driven image and both
header width calculations in the conclusion of `drive_checked_header`.
For [loading followed by paged emission](RegScript/RV/Load/Emit.lean)
it checks for both linked images, the wire comparison, the unread
suffix, the retained Huffman table and the callback results.
The audit checks dependencies of these public theorems against `propext`,
`Classical.choice` and `Quot.sound`. This catches a dropped proof import.
Reviewers still need to check the hypotheses and the specification.

The instruction column bounds the proved paths through return or
transfer to a host function. The byte count includes any embedded callees
and the instruction count includes every call. A loop or repeated call
can execute some instructions more than once.
The proofs quantify over inputs satisfying the bounds in the linked
theorems. For example, `floor_log2` requires a positive argument and
the hash helpers assume the specified operand limits.

| Verifier entry | Bytes | Instructions | Result and data accesses |
| --- | ---: | ---: | --- |
| [`rs_byte`](RegScript/RVReader.lean) | 48 | 12 | Read one byte if present and advance exactly once. |
| [`rs_take`](RegScript/RVReader.lean) | 72 | 18 | Return a span or skip it, including the null output and empty input cases. |
| [`rs_compact`](RegScript/RVReaderCompact.lean) | 184 | 80 | Check all widths, truncation and the store on nonminimal rejection. |
| [`rs_uleb32`](RegScript/RVUleb.lean) | 228 | 54 | Recover the acceptance bit, output store and unread suffix. |
| [`rs_reserve_transaction`](RegScript/RV/Reserve/Entry.lean) | [800 including linked readers](RegScript/RV/Reserve/Image.lean) | 8 for null arguments, 12 for an excessive block balance | Reject bad pointers before any load and reject an excessive unsigned balance before stack allocation. |
| [`skip_literal`](RegScript/RVLiteral.lean) | 108 | 17 | Reject an oversized literal or tail-call `rs_take` with a null output. |
| [`skip_vector`](RegScript/RVVector.lean) | 216 | 56 | Skip the prefix, read the count through a stack local and skip the indicated payload. |
| [`units`](RegScript/RV/Charge/Units.lean) | 16 | 4 | Round up for any positive divisor when the sum fits. |
| [`debit`](RegScript/RVCharge.lean) | 40 | 10 | Reject an underfunded charge or update both counters. |
| [`charge_repeat`](RegScript/RVCharge.lean) | 56 | 12 | Reject zero before reading the budget, otherwise charge by length. |
| [`blocks`](RegScript/RVPricing.lean) | 12 | 3 | Padded hash block count. |
| [`vector_work`](RegScript/RVPricing.lean) | 24 | 6 | Block and part charges. |
| [`path_blocks`](RegScript/RVPricing.lean) | 56 | 14 | Separate leaf and parent padding. |
| [`declared_path_work`](RegScript/RVPricing.lean) | 60 | 15 | Declared price using parent padding. |
| [`declared_chain_work`](RegScript/RVPricing.lean) | 104 | 26 | Declared price including prefix revisits. |

| Compact Zstd entry | Bytes | Instructions | Result and data accesses |
| --- | ---: | ---: | --- |
| [`page_slot`](RegScript/RVSlot.lean) | 80 | 20 | Slot and exact reads for each present page of an admitted schedule. |
| [`le16`](RegScript/RVZstd.lean) | 20 | 5 | Two little-endian bytes in compiler load order. |
| [`le32`](RegScript/RVZstd.lean) | 44 | 11 | Four bytes and the ABI sign extension of the result. |
| [`smaller`](RegScript/RVZstd.lean) | 12 | 3 | Unsigned minimum, including arguments with bit 31 set. |
| [`take`](RegScript/RVZstd.lean) | 44 | 9 | Input cursor and remaining length, including rejection. |
| [`read_prefix`](RegScript/RVPrefix.lean) | 356 | 81 | Check compact length, schedule padding and payload size, including partial writes on rejection. |
| [`z16_size`](RegScript/RVSize.lean) | 436 | 101 | Call `read_prefix`, check the destination and store the size only on success. |
| [`field`](RegScript/RVZstd.lean) | 40 | 10 | Extract up to 32 bits and update the word. |
| [`floor_log2`](RegScript/RVZstdLog.lean) | 148 | 35 | Highest set bit of every positive 32-bit input. |
| [`start_bits`](RegScript/RVZstdLog.lean) | 184 | 42 | Reverse stream initialization, including the second load of the last byte. |
| [`look`](RegScript/RVZstdBits.lean) | 188 | 56 | Aligned reverse window on both the short loop and eight-byte path. |
| [`resolve_offset`](RegScript/RVOffset.lean) | 100 | 18 | Select a repeat distance or insert a new one, return the sign-extended word and update the three recent distances in place. |
| [`destination`](RegScript/RVDestination.lean) | 140 | 32 | Install a new slot owner and current pointer at a page boundary. Return the physical address for any admitted output position. |
| [`advance`](RegScript/RVAdvance.lean) | 76 | 18 | Update position and return or transfer with the visitor address, four arguments and original return address. |
| [`read_literals`](RegScript/RV/Load/Entry.lean) | 4,312 | 4 empty, 28 to check width, 43 for short headers, 71 for flat sections, 78 for compressed dispatch, 85 for two tree errors, 132 for single-stream reuse, 285 for four-stream reuse | The [width check](RegScript/RV/Load/Width.lean) covers all four kinds. [Short headers](RegScript/RV/Load/Reject.lean) fail after restoring the caller. [Raw and repeated literals](RegScript/RV/Load/Parsed.lean), [single-stream reuse](RegScript/RV/Load/ReuseParsed.lean) and [four-stream reuse](RegScript/RV/Load/FourReuse.lean) agree with the reference loader through return. |
| [`copy_literals`](RegScript/RV/Copy/Model.lean) | 652 | 35 raw, 23 repeated, 25 empty coded, 31 + 174 per requested byte otherwise | [Literal reads](#which-literal-copies-are-verified) through return, including Huffman stream transitions and rejection. |
| [`emit_literals`](RegScript/RV/Emit/Wire.lean) | 1,512 | 32 empty. Contiguous entry budgets of 57 raw, 37 repeated or 53 + 174 per coded byte. After a host call allow 22 for raw or 20 for repeated. For n paged bytes allow 50 + 243n at entry, 20 + 243n per resume and 2n + 1 transfers including return. | [Both paths through return](#how-far-does-literal-emission-run), including page callbacks and the stopping point on failure. |
| [`emit_paged_match`](RegScript/RV/Match/HostResult.lean) | 892 | 120 at entry, 105 after `memcpy`, 93 after a visitor | [Wire result](RegScript/RV/Match/Wire.lean), physical buffer, last-use updates and ordered page snapshots through return, including [eviction](RegScript/RV/Match/Failure.lean). |

The inventory also checks individual steps inside `rs_reserve_transaction`.
[`drive_item`](RegScript/RV/Reserve/Item.lean) starts at the record loop,
[`advance`](RegScript/RV/Reserve/Add.lean) updates the total and moves to
the next record or the exit, and [`finish` and `reject`](RegScript/RV/Reserve/Return.lean)
restore saved registers from the frame. The [model](RegScript/RV/Reserve/Model.lean)
agrees with `Admission.reserve` for any list of records under the balance
limit. A proof connecting those machine steps from entry through every
iteration and return remains open.

### How does a call use a proved leaf?

The [linked interpreter](RegScript/RVLinked.lean) fetches the actual
instructions that compute a jump target and a return address. At a
callee entry, `embedded` checks each decoded instruction against the
standalone image, relocating its local branches. The `compose` theorem
transports the leaf trace to this location. The proof accounts for
every instruction the callee consumes. On early return, the continuation
gets the unused budget too.

For example, [`skip_vector`](RegScript/RVVector.lean) allocates 32 bytes
and saves `ra` and `s0`. It reaches `rs_take` at word 24 with word 9 as
its return address. On success it calls `rs_byte` at word 42 and can
reach `rs_take` again with word 20 as its return address. The same
[composition rule](RegScript/RVFrame.lean) checks each return. Every
exit must restore the incoming stack pointer and protected registers,
return through the incoming `ra` and put the specified result in `a0`.
The proof assumes an aligned return address outside the image.

### Why use a separate optimized definition?

Consider the [slot calculation](RegScript/RVSlotOptimized.lean).
For pages `i ≥ 64`, the source computes `bit = (i - 64) * 6`.
Clang computes `x = (i << 3) - (i << 1)` and uses `(x - 384) >> 3`
for the byte offset and `x & 6` for the shift. The shift agrees with
`bit & 7` because 384 is divisible by eight and `x` is even.

1. Prove that the optimized calculation has the same result **and load
   width** as the generated reader. This proof uses the original wire
   theorem. It needs no registers or machine instructions.
2. Decode the committed bytes and execute the instructions with
   arithmetic operations left abstract. `execute` checks by definitional
   equality that the register updates and branches produce the stated
   sequence of requests for every initial register file.
3. Instantiate the [RV64 operations](RegScript/RV64.lean). The
   [machine arithmetic lemmas](RegScript/RVSlotMachine.lean) account
   for sign extension, truncation and masked shifts. Admission supplies
   the bounds for each load. A direct slot needs no memory access.

The same split handles the [unrolled ULEB loop](RegScript/RVUlebOptimized.lean).
The [instructions](RegScript/RVUlebExec.lean) test continuation with a
signed byte load on the first digit and a shift into the sign position
on later digits. [Both tests](RegScript/RVUlebMachine.lean) select the
same branches as the wire reader. Every consumed digit advances the
cursor, including an invalid final digit. [`call_cursor`](RegScript/RVUleb.lean)
uses the physical reader's count and optional output for the instruction
trace. Rejection leaves the result untouched. The contract requires
the memory at the supplied address to provide the same unread bytes.

Clang also compiles the [highest-set-bit loop](RegScript/RVZstdLog.lean)
to shifts, masks and a multiply. Each shift doubles the run of ones
below the highest set bit. Lean proves that filling the word this way
leaves just 32 possible masks, including the sign-extended case. The
kernel evaluates the remaining computation on those masks. This covers
every positive 32-bit input.

### What does a memory trace guarantee?

[`Trace.reaches`](RegScript/RV64.lean) checks every data address, access
width and value in order. A normal return must supply the result in
`a0`. A transfer out of the image exposes its target and registers.
The `advance` proof can end at a visitor. The match proof resumes the
linked code after each external call under the host contracts below.
The leaf decoder rejects writes to protected registers. Linked callers can save and restore them.
Unknown instructions, invalid fetches and exhausted instruction budgets
fault. A fault cannot satisfy either exit condition.

[`Trace.drive`](RegScript/RVRam.lean) supplies loads from little-endian
byte memory, applying each store before the next request. For every
proved trace whose reads agree with that memory, `reaches_drive` proves
the exit condition and final memory. `drive_outside` proves preservation
of every byte outside the write set. This consistency premise matters
when `start_bits` reads the last byte again after storing a pointer.

For [`debit` and `charge_repeat`](RegScript/RVChargeMemory.lean), the
proof discharges consistency given just the two initial counter values.
Clang writes spent before remaining, reversing the source store order.
Both values come from the original pair. A failed charge preserves every
byte. A successful one preserves all bytes outside offsets 16 through 23.

The following RAM proofs start from the given input objects.
The stack contents can be arbitrary.

* [`skip_literal`](RegScript/RVLiteralMemory.lean) needs only length and
  position. Only the cursor can change, and only on success.
* [`skip_vector`](RegScript/RVVectorMemory.lean) can consume the prefix
  and count before discovering a short payload. The proof tracks that
  partial progress and the precise stack bytes it can overwrite.
* [`read_prefix`](RegScript/RVPrefixMemory.lean) can update its input and
  tape records before rejection. It preserves all bytes outside them.
* [`z16_size`](RegScript/RVSize.lean) keeps both records inside its
  48-byte frame. A failed query leaves memory outside the frame intact.
  A successful query writes the size to the eight-byte destination.
* [`resolve_offset`](RegScript/RVOffsetMemory.lean) starts with three
  little-endian words and a positive first distance. For every positive
  32-bit code it checks the selected distance, all three updated words
  and preservation outside the 12-byte array. Without preceding literals,
  repeat code 3 can decrement one to zero. The sequence must then fail.
  `drive_step` recovers the offset field from every accepted sequence
  step and proves that running the leaf gives the command's distance
  and updated history. It assumes the earlier history is in RAM and
  its first distance is positive. It does not execute the caller's
  inlined instructions.
* [`destination`](RegScript/RVDestinationMemory.lean) updates the
  owner before any subsequent match read. `drive_source` runs the
  standalone slot lookup on the updated memory and proves the owner
  test equivalent to source availability, including immediate eviction.
* [`emit_paged_match`](RegScript/RV/Match/Memory.lean) saves thirteen
  registers in a 112-byte frame. `drive_stale` starts with the actual
  output record and tape. At a page boundary it installs the destination
  owner **before** testing the source. If distinct pages share a slot, the
  installation can evict the source. Rejection then leaves the new
  owner and current pointer in memory, restores the saved registers
  and returns false without reading a byte of match data.

### What reaches the first match copy?

[`drive_first`](RegScript/RV/Match/First.lean) assumes a nonempty match
that fits the remaining output and a live first source. The slot bytes
must represent the replay of the logical output so far. The proof runs
the linked image against RAM, including the [optional last-use store](RegScript/RV/Match/Access.lean)
and the buffer pointer load that follows it.

1. Clip the [fragment length](RegScript/RV/Match/Fragment.lean) to the
   remaining length and the space on both 2,048-byte pages.
2. Select one of [six call sites](RegScript/RV/Match/Copy.lean). A
   nonoverlapping fragment of 2 to 64 bytes starts with a fixed copy of
   2, 4, 8, 16 or 32 bytes. Otherwise the first copy uses the smaller of
   the match distance and the fragment length.
3. Verify the jump to `0x12000`, the return address and all three
   arguments. The [physical ranges](RegScript/RV/Match/Range.lean) are
   disjoint and inside the buffer, and each requested source byte
   equals the corresponding byte of the logical history.
4. Apply the [`memcpy` memory contract](RegScript/RV/Match/Host.lean)
   to those register arguments. The entire buffer then agrees with
   [replaying the logical copy](RegScript/ZstdReplayCopy.lean), and the
   copy itself leaves all bytes outside the buffer unchanged.

### Which literal sections can the machine load?

For raw and repeated literals, [`drive_flat_load`](RegScript/RV/Load/Parsed.lean)
compares the linked `read_literals` return with `LiteralSource.load`.
This includes empty input and incomplete headers.
It assumes the reader points at the supplied bytes and that the
[reader, literal record, stack and input](RegScript/RV/Load/Layout.lean)
are disjoint. The input must also stay clear of the emitter's stack,
output record and page buffer. Success establishes the emitter's
`Loaded` invariant, preserves the prior tree in the parser result and
proves the updated reader points to the exact unread suffix.

The [count proof](RegScript/RV/Load/Count.lean) covers one-, two- and
three-byte headers. A raw payload consumes the regenerated count in
bytes. A repeated run consumes one byte even when the count is zero.
The [payload check](RegScript/RV/Load/Payload.lean) leaves the literal
pointer untouched if the count exceeds the output limit and stores a
null pointer if the payload is short. The [field proof](RegScript/RV/Load/Fields.lean)
reads back the two records on success.

For Huffman sections, [`drive_coded_load`](RegScript/RV/Load/CodedInput.lean)
compares the linked loader to the reference parser through tree selection.
The [header read](RegScript/RV/Load/Word.lean) assembles three, four or
five bytes. The [size checks](RegScript/RV/Load/Sizes.lean) split that
word into two 10-, 14- or 18-bit fields. An unsigned comparison of the
decremented regenerated count against the limit rejects both zero and
excessive output. An incomplete header or payload also returns failure.

Once the sizes pass, the [reader](RegScript/RV/Load/Dispatch.lean)
advances past the compressed span. The proof identifies its bytes in
RAM, the literal kind and count, and the precise sequence input that
remains. The reference computation continues with `loadPayload` on
those same spans. The machine continues at instruction index 84 for
a new tree or 154 for reuse.

[`drive_tree_error`](RegScript/RV/Load/Tree.lean) proves rejection
through return for a new tree with zero payload bytes and for reuse
with no prior tree. The latter assumes the frame's four-byte table
log starts at zero and is disjoint from the stack saves and mutable
records.

For kind 3 and format 0, [`drive_reuse`](RegScript/RV/Load/ReuseParsed.lean)
checks the loader with an existing table log. To establish the
[emitter invariant](RegScript/RV/Load/ReuseLoaded.lean) the caller
supplies its log and entries, space for the 92 bytes of literal fields
and [separation from the mutable regions](RegScript/RV/Load/ReuseArea.lean).
The [inlined initializer](RegScript/RV/Load/Start.lean) rejects an
empty stream or a zero final byte. On success it reads the last byte
twice, once on each side of the pointer store. The [marker proof](RegScript/RV/Load/Marker.lean)
covers both the shortcut for byte one and the optimized logarithm.
The resulting pointer, bit count and segment fields establish `Loaded`
in the returned RAM. The reader still identifies every byte left for
sequences and the same table remains available.

For kind 3 and formats 1 through 3, [`drive_four`](RegScript/RV/Load/FourReuse.lean)
assumes a nonzero prior log below 2³¹. The loader needs no table entries
to initialize the cursors. The [size checks](RegScript/RV/Load/Jump.lean)
require at least six regenerated literals and six bytes for the jump
table. Each of the [three unrolled reads](RegScript/RV/Load/JumpPart.lean)
uses a little-endian length. An empty slice, a length beyond the
payload or a zero last byte fails before installing that cursor.

The first three streams each supply the literal count divided by four,
rounded up. Only counts [6 and 9](RegScript/RV/Load/Fourth.lean) use
all the literals in those streams. For either count the fourth stream
must contain just the marker with zero data bits. The [last check](RegScript/RV/Load/Tail.lean)
stores the bit count before rejecting extra bits. The [combined proof](RegScript/RV/Load/Parts.lean)
threads the actual RAM through the jumps and restores the caller on all
paths. Success gives the [same four segments](RegScript/RV/Load/FourParsed.lean)
as the recursive parser and the exact stores for the four cursors.
For all four reuse formats, [`drive_reuse_load`](RegScript/RV/Load/ReuseLoaded.lean)
takes a populated table and proves the emitter's `Loaded` invariant.
The [four-stream proof](RegScript/RV/Load/FourLoaded.lean) reads back
[all four cursors](RegScript/RV/Load/FourFields.lean), connects them to
the [original input slices](RegScript/RV/Load/Spans.lean) and proves the
live bytes survive stack and output writes. The [live cursor list](RegScript/RV/Load/FourCursors.lean)
ends at the third stream exactly when the fourth has zero symbols.
For a new tree, the [header step](RegScript/RV/Tree/Header.lean)
checks the extent and branches to rejection, compressed weights or
direct weights. The [direct loop step](RegScript/RV/Tree/Nibble.lean)
extracts one high or low nibble, stores its weight and advances or
exits the loop. Construction of a complete new Huffman tree remains open.

### Which literal copies are verified?

[`drive_plain` and `drive_repeated`](RegScript/RV/Copy/Model.lean) start
at `copy_literals` and compare the returned RAM to
[`LiteralSource.read`](RegScript/ZstdLiterals.lean). Both prove that
the earlier logical output is unchanged, every appended byte is at
the corresponding destination address and the count decreases by
the request size. Only the raw copy advances the source pointer.
The caller supplies the count and capacity checks, a valid source,
and a destination separate from the record and 64-byte stack frame.

One raw byte uses a load and store, so the two addresses may coincide.
Other raw lengths call `memcpy` at `0x12000` on disjoint spans.
Repeated literals load a single byte before calling `memset` at
`0x12004`. The [host model](RegScript/RV/Copy/Host.lean) applies these
memory contracts to the actual arguments, then resumes at the link
computed by the binary. It allows arbitrary changes to caller-saved
registers. The caller has 17 instructions after `memcpy` and 15 after
`memset`. The [stack proof](RegScript/RV/Copy/Frame.lean) checks all
seven restored words, including the original return address.

[`drive_coded`](RegScript/RV/Copy/Return.lean) proves the return value
for both Huffman kinds by comparing a whole request with
`LiteralSource.copy`. On success the remaining literal count, every
appended byte and the [unread streams](RegScript/RV/Copy/Suffix.lean)
agree. A request can start partway through one stream and cross into
later streams. A zero-byte request needs no window load.

1. The [stream selector](RegScript/RV/Copy/Start.lean) debits the smaller
   of the request and the stream's available literals before decoding.
2. The [inlined lookahead](RegScript/RV/Copy/Look.lean) reads up to eight
   bytes. Each [group](RegScript/RV/Copy/Group.lean) writes up to five
   symbols using the packed table in RAM. Each width is at most 11,
   so the group uses at most 55 bits of the aligned window.
3. The [bit check](RegScript/RV/Copy/Iteration.lean) can reject **after**
   the writes. Even on failure the proof confines changes to the stack,
   literal record and destination. Callers must discard partial output.
4. The [stream loop](RegScript/RV/Copy/Streams.lean) rejects leftover
   bits when a stream is exhausted. Otherwise it either returns or
   repeats with the next bit cursor. The instruction bound allows a
   fresh group and a stream transition for every output byte.

[`drive_drain`](RegScript/RV/Copy/Drain.lean) allows **any partition
of the remaining count** into requests on a contiguous destination.
For example, decoding 22 literals as `2, 4, 0, 10, 6` has the same
acceptance and successful output as draining all streams at once.
The [caller](RegScript/RV/Copy/Calls.lean) sets the arguments for each
call and carries the actual returned RAM forward. The proof starts
with valid cursors once. Each successful call establishes the input
conditions for the next one. At the end the remaining count is zero
and the adjacent output spans form one append. An error stops the
series even if an earlier request has already produced output.

The [wire theorems](RegScript/RV/Copy/Wire.lean) compare these results
to `wireReadLiterals bitRead`, which reads one bit at a time and scans
Huffman runs. They assume `LiteralSource.load` has parsed the supplied
payload and that the machine starts with the corresponding data.
For raw and repeated literals the proof uses one full request. For
Huffman literals it permits any partition. The result identifies the
literal bytes, the next entropy tree and the input left for sequences.
Only the copy runs on the linked machine in this comparison.

The [input invariant](RegScript/RV/Copy/Cursors.lean) assumes a filled
Huffman table, live input spans disjoint from the destination and
mutable records, and at most four live streams with their cursors in
RAM. It omits an empty final stream. The caller checks that such a
stream contains only its end marker. `drain_marker` proves that dropping
it preserves the reference result. The linked loader establishes the
cursor invariant for every reuse format. A [partial request](RegScript/RV/Emit/End.lean)
produces the same bytes or failure with or without the checked marker.
This preserves the first failed fragment when comparing against the
parser's full list. The caller model reuses an initial register file
with fresh arguments.

### How far does literal emission run?

**Contiguous output is proved through return.** The
[empty request](RegScript/RV/Emit/Frame.lean) reads none of the three
pointer arguments. For nonempty requests the [entry instructions](RegScript/RV/Emit/Start.lean)
load the tape pointer. When it is null the emitter computes the
destination and stores the full new position **before** reading any
literal bytes. If a Huffman group fails, the caller sees that advanced
position and may see partial output.

The [raw and repeated proofs](RegScript/RV/Emit/Model.lean) check the
inline byte copy and the calls to [memory functions](RegScript/RV/Emit/Host.lean).
The [coded proof](RegScript/RV/Emit/Return.lean) compares the returned
status and RAM with `LiteralSource.copy` across stream boundaries.
Live inputs must survive both the [112-byte stack frame and position
write](RegScript/RV/Emit/Area.lean). For a full nonempty section at output
position zero, the [wire theorems](RegScript/RV/Emit/Wire.lean) identify
the decoded bytes, next tree and remaining payload under the same
parsed-header assumption as the standalone copier.

**Why can one proof cover three copies of the Huffman loop?**
Clang inlined the loop twice. The [instruction comparison](RegScript/RV/Emit/Rename.lean)
checks a permutation of the registers and a relocation of each branch
against the decoded bytes. For paged output it covers the 72-word
group loop and a 12-word trailer under separate register assignments.
For contiguous output it covers 98 words including more of the
surrounding stream logic. A [region](RegScript/RV/Copy/Region.lean) passes the remaining
instruction budget, PC and registers to the enclosing function at
each exit. Induction on that budget proves equality of the traces,
including every RAM request. The [group proof](RegScript/RV/Emit/Groups.lean)
therefore applies to both inlined copies, including their jumps to
word 347 on bit overdraw. The [stream induction](RegScript/RV/Copy/StreamLoop.lean)
then composes segments in all three paths.

**Paged output is proved through return.** [`drive_paged`](RegScript/RV/Emit/Paged.lean)
starts at the linked entry. Given a non-null schedule, admitted prefix,
[disjoint regions](RegScript/RV/Emit/State.lean) and a [loaded source](RegScript/RV/Emit/Source.lean),
it covers any request within the unread literal count and remaining
output space. The unread count must be below 2³¹.
The [dispatcher](RegScript/RV/Emit/Service.lean) models the standard
memory calls. Its visitor can read RAM and change caller-saved registers.
The visitor leaves RAM unchanged.

A [fragment](RegScript/RV/Emit/Fragment.lean) ends at the next 2 KiB
boundary or the end of the request, whichever comes first. It can
consume parts of several Huffman streams. [Splitting the request](RegScript/RV/Emit/Split.lean)
preserves the logical bytes, remaining cursors and bit errors.
After a successful fragment, [replay](RegScript/RV/Emit/Replay.lean)
describes the whole buffer, including the unwritten suffix of a
reused slot. The next lookup can select any slot in the allocation.
All live input spans stay outside that entire buffer.

The [loop proof](RegScript/RV/Emit/Pages.lean) recovers the cursor and the
ordered snapshots of every completed page, including a short final page.
For example, a request starting at byte 2,040 can finish the first page
with eight bytes. An enabled visitor receives all 2,048 bytes. If the
next fragment [fails](RegScript/RV/Emit/Stop.lean), the position stays at
2,048 and the visitor receives no part of the failed fragment. Its slot
may already have a new owner and tentative bytes. Outside the output
record, literal record and slot buffer, memory agrees with the state
after the stack saves. The [emulator tests](check_rv64_execution.py)
compare whole calls with individual fragment copies, including this
order of events.

For a full section after any established output prefix,
[`drive_paged_wire`](RegScript/RV/Emit/PagedWire.lean) compares the return
with `wireReadLiterals bitRead`. Success appends the decoded bytes,
identifies the next tree and unread payload and leaves zero literals.
The [parser assumption](RegScript/RV/Emit/Parsed.lean) includes validation
of any empty fourth Huffman stream.

[`drive_existing_pages`](RegScript/RV/Load/Emit.lean) runs both linked
helpers for every literal kind that leaves the tree unchanged. The
[loader](RegScript/RV/Load/Existing.lean) accepts raw and repeated
literals without a table. A reuse request with no prior tree sees the
zero frame log and fails. With a populated table it covers both one
and four streams. Any parser error stops before emission.

On success the caller reads the request length from the returned
record. The emitter runs on the loader's RAM. The [prior page state](RegScript/RV/Load/Pages.lean)
accounts for the existing output, owners and schedule. The comparison
with the bit reader includes the output position and delivered pages
even when decoding fails. An installed table survives emission,
including consumption of the last cursor.

This covers one request for the entire section. The caller supplies
both sets of argument registers apart from the computed length, an
admitted schedule, valid memory, the existing output, any prior
table and the host contracts. The proof still needs to connect the section to the
admitted block, execute the `compressed_block` instructions that
select the calls, handle interleaved matches and carry the table
between blocks.

### How far does the match proof run?

[`drive_host`](RegScript/RV/Match/HostResult.lean) starts at the linked
`emit_paged_match` entry. It proves that `a0` returns 1 exactly when
the [bytewise wire copy](RegScript/ZstdOutput.lean) succeeds for the
distance and length in `a1` and `a2`. It accounts for the cursor, the
entire physical buffer, each enabled last-use entry and the pages
delivered to the visitor. The proof assumes an admitted prefix, a
[valid layout](RegScript/RV/Match/Layout.lean), an initial output record
and slot contents representing the decoded bytes so far. The caller
must bound the request by 16 KiB and the remaining output space.

1. [Check the distance](RegScript/RV/Match/EarlyMemory.lean) even for a
   zero-length request. The helper rejects a zero distance, a distance
   beyond the decoded prefix or a distance over 16 KiB. A valid empty
   match succeeds without a visit.
2. For a live fragment, the [two-end path](RegScript/RV/Match/Fixed.lean)
   can write some bytes twice. The [expanding path](RegScript/RV/Match/Double.lean)
   starts with a seed and doubles it until the remainder fits. One byte
   and eleven doublings cover a page. Both paths reach word 194 with
   the [same memory effect](RegScript/RV/Match/Replay.lean).
3. [Advance the cursor](RegScript/RV/Match/Observe.lean) and visit each
   completed destination page once in ascending order. A source boundary
   alone cannot cause a visit. The visitor gets the entire page, including
   bytes from before the match. A short page is due only at the declared
   end of output. [Later copies](RegScript/ZstdVisitPrefix.lean) preserve
   the logical prefix, so even a page whose slot is reused can be compared
   with the final wire output.
4. [Repeat the owner check](RegScript/RV/Match/Loop.lean) on the updated
   record or [restore the caller's frame](RegScript/RV/Match/Settle.lean).
   A [successful match](RegScript/RV/Match/Complete.lean) leaves the record
   and buffer ready for the next request. On [rejection](RegScript/RV/Match/Failure.lean)
   the cursor stays at the first unavailable fragment. Installing that
   destination can change the owner, but only completed fragments affect
   the buffer, visits and [last-use table](RegScript/RV/Match/Table.lean).
   Each halfword agrees with [`Native.stores`](RegScript/ZstdPlan.lean)
   from its value at entry. This is the planner's paged match update.
   The separate fast path for a local sequence can skip the update.

[`drive_wire`](RegScript/RV/Match/Wire.lean) proves these paths for every
allowed host return. The [dispatcher](RegScript/RV/Match/Dispatch.lean)
identifies calls by target address. The caller, `memcpy` at `0x12000`
and an enabled visitor must have distinct addresses. The [dispatch proof](RegScript/RV/Match/Deliver.lean)
allows twelve copies and one visit per fragment. Seventeen fragments
plus the final return give a conservative bound of 222 transfers.
Instruction budgets restart at each return to linked code.

The dispatcher models [`memcpy`](RegScript/RV/Match/Calls.lean) as an exact
copy on disjoint spans with no other RAM writes. Its host functions
must meet their contracts on all inputs and return to the actual link.
Caller-saved registers, including `ra`, may be clobbered.
The visitor may change its own state while [preserving](RegScript/RV/Match/Protect.lean) the 112-byte
stack frame, 184-byte output record, schedule bytes, up to 128 KiB of
slots and an optional two-byte entry per output page. The log records
the context, logical offset and bytes at transfer. The theorem makes
no claim about how the visitor retains or hashes them. Treat all output
as provisional until decoding and authentication succeed.

[`drive_native`](RegScript/RV/Match/Native.lean) compares the same run
with `Native.ownerCopy` from the [sequence model](RegScript/ZstdNativeOutput.lean).
Success reestablishes the input invariant for a later match. Given a
visitor log that already agrees with `Physical.observed` for the completed
input pages, [appending this match's payloads](RegScript/RV/Match/Stream.lean)
extends that agreement through the last completed output page.
For example, ending 512 bytes into a page leaves those 512 bytes pending
unless the cursor has reached the declared end of output.

For narrower checks, [`drive_single`](RegScript/RV/Match/Single.lean)
gives the exact final RAM expression for a single quiet fragment.
[`drive_callback`](RegScript/RV/Match/Callback.lean) stops at a due first
visitor and checks its link and byte span. The [release image](#compact-zstd-in-the-release-image)
proof follows the linked match, literal and entropy code through
return from both public P2 calls.

### Can a match consume the output of the literal emitter?

[`drive_pair`](RegScript/RV/Emit/Pair.lean) connects the two linked helpers
on the paged sequence path. Given a remaining literal section that
decodes successfully, [the requested prefix](RegScript/RV/Emit/Extract.lean)
equals `Native.emit` and the remaining cursors decode its exact suffix.
With zero literals the caller [skips emission](RegScript/RV/Emit/BeforeMatch.lean)
and passes the original RAM directly to the match. Otherwise the match
reads the RAM returned by the emitter, including all slot replacements.
Its return agrees with `Native.ownerCopy`, including when a source page
has already been evicted.

On success the two visitor logs extend the observed byte stream in
order. The [match write bounds](RegScript/RV/Match/Outside.lean) protect
bytes outside the stack frame, mutable output fields, slot buffer and
optional last-use table whenever the visitor also preserves them.
With the paired proof's read-only visitor and planning disabled,
[unread literal bytes, tables and cursors](RegScript/RV/Emit/Restore.lean)
remain available for the next request. This includes the output size
field even with callbacks disabled.

The caller supplies argument registers for each standalone image,
the bounds and the choice of the paged path. The proof leaves the
instructions that make those choices in `compressed_block`, its
local-copy path and preservation of unread literals with an enabled
planning table open.

### What remains trusted?

The [decoder and instruction rules](RegScript/RV64.lean) and
[linked control flow](RegScript/RVLinked.lean) form a handwritten
sequential subset. Review them against the [base encodings](https://docs.riscv.org/reference/isa/unpriv/rv32.html),
[RV64I word operations](https://docs.riscv.org/reference/isa/unpriv/rv64.html)
and [calling convention](https://riscv-non-isa.github.io/riscv-elf-psabi-doc/).

The [Sail check](sail/README.md) verifies both decoding and encoding
for all 2,815 instruction occurrences in the 33 helper images.
It checks register and memory effects on a flat machine, including
the actual Sail register accessors and sequential byte operations.
Eight leaf images with no data accesses have return proofs. The
[linked verifier](#linked-rv64-verifier) uses the same instruction
rules. A word check alone does not establish a function's behavior.

Review the pinned upstream translation to Lean, the selection of
handlers and decoder prefix in [check.py](sail/check.py), the flat
memory interface and the handwritten fetch loop. The decoder proof
works for any continuation after the selected prefix. Execution
checks allow Sail's `sys_enable_experimental_extensions` platform
flag in addition to the standard Lean axioms.

The caller supplies ABI arguments, valid aligned storage, the stated
record layouts, disjoint regions where required and a valid return
address. Code and RAM are separate in the model. The caller must
keep writes away from the linked code and meet the ABI stack alignment.
Byte loads and stores in this model cannot trigger alignment faults.
The proofs assume ordinary RAM, stable code and uninterrupted execution.
They omit the loader, hardware traps and timing.
Instruction bounds have no effect on consensus charges.

A compiler or linker change can produce different bytes. Recheck the
images and proofs together. Inlined copies, the full executable and
other targets each require a separate argument. The [emulator tests](check_rv64_execution.py)
compare the same bytes against a second execution engine. For live
matches the emulator simulates `memcpy` and visitor returns, overwriting
caller-saved registers at each return. Cases include the twelve-call
fragment and a 16 KiB match split into seventeen pieces. The latter
delivers nine pages on success, one before eviction at page 64 or seven
before eviction at page 70. The tests compare the full physical buffer,
owner table, retained spans and planner entries with a bytewise model.
The literal tests check host arguments, records and destination guards
on raw, repeated and Huffman copies. They include a stream with too few
bits for the last group and one with extra bits at a stream boundary.
Five successive calls reuse one cursor record across the four streams.
The loader tests cover all 256 final bytes and 69 four-stream cases
across three widths. They check the installed cursors, missing streams,
oversized lengths and stray bits in an unused lane. Thirteen paired
cases pass the loader's returned RAM to the emitter at the last byte
of page 63. They cover raw and repeated literals with and without a
table, zero-length requests, every reuse format and both counts with
an unused fourth stream. Removing the final symbol leaves the completed
page visible and prevents delivery of page 64.
The [mutation tests](check_source_changes.py) require Lean to reject a
changed tape offset, page-count shift or repeat-distance decrement,
a narrowed cursor, budget or page-owner store, a return that bypasses
the page visitor, a jump four bytes past the intended callee entry,
addition in place of match distance subtraction, subtraction in place
of copy growth, a truncated position update and a visitor jump that
writes `t0` instead of `ra`. They also check a misplaced return-address
spill, a Huffman lookup displaced by one table entry and a reversed
branch at the bit budget check. Loader mutations reverse the compressed
count check and the marker shortcut, misread the second jump and
replace the final stream's acceptance disjunction with a conjunction.

## Resident verifier

The [verifier language](RegScript/Verifier/IR.lean) distinguishes locations
from loaded values and explicit casts from implicit conversions. Its
[printer](RegScript/Verifier/Printer.lean) emits C11. Its [tree projection](RegScript/Verifier/Trees.lean)
accounts for the two common LP64 choices for `uint64_t`, `unsigned long`
and `unsigned long long`. The projection checks C types chosen by Clang.
It does not prove pointer provenance, behavior on allocation failure or
that these expressions are free of undefined behavior. A number of local
width proofs also cover 32-bit `size_t`. The complete verifier tree check
currently targets LP64.

| Production file | Program and independent tree check |
| --- | --- |
| [verify.c](../interpreter/verify.c) control flow | [Driver](RegScript/Verifier/Programs/Walk.lean) · [Trees](RegScript/Verifier/Source/Walk.lean) · [Literal bounds](RegScript/CSourcePolicyRead.lean) · [Repeat charge](RegScript/CSourceCharge.lean) |
| [verify.c](../interpreter/verify.c), [scan.h](../interpreter/scan.h) and [pages.c](../interpreter/pages.c) routines and batches | [Directory and batch programs](RegScript/Verifier/Programs/Batch.lean) · [Trees](RegScript/Verifier/Source/Batch.lean) |
| [workspace.c](../interpreter/workspace.c) and [internal.h](../interpreter/internal.h) | [Allocator](RegScript/Verifier/Programs/Workspace.lean) · [Trees](RegScript/Verifier/Source/Workspace.lean) · [Charging](RegScript/ChargePrograms.lean) · [Trees](RegScript/ChargeTrees.lean) |
| [memory.c](../interpreter/memory.c) | [Cursor](RegScript/Verifier/Source/Stack.lean) · [Cells](RegScript/CellTrees.lean) · [Segments](RegScript/MemoryTrees.lean) · [Operands](RegScript/OperandTrees.lean) · [Bank storage](RegScript/DequeTrees.lean) · [Bank operations](RegScript/DequeOpTrees.lean) |
| [values.c](../interpreter/values.c) | [Programs](RegScript/Verifier/Programs/Value.lean) · [Trees](RegScript/Verifier/Source/Value.lean) |
| [policy.c](../interpreter/policy.c) | [Programs](RegScript/Verifier/Programs/Policy.lean) · [Trees](RegScript/Verifier/Source/Policy.lean) |
| [hash.c](../interpreter/hash.c) | [Programs](RegScript/Verifier/Programs/Hash.lean) · [Trees](RegScript/Verifier/Source/Hash.lean) · [Pricing](RegScript/HashPricing.lean) · [Trees](RegScript/HashPricingTrees.lean) |

Count imports by translation unit and function name. Both
`values.c` and `z16.c` define `field`. The former extracts up to eight bits
from a span in [the value reader](RegScript/CSource/Value/Field.lean).
The latter consumes high bits of a word in [the sequence reader](RegScript/ZstdSequences.lean).
The verifier has 25 definitions in `verify.c`, 2 in `pages.c`, 24 in `memory.c`, 5 in
`workspace.c`, 11 in `values.c`, 17 in `policy.c` and 14 in `hash.c`.
The headers add 4 in `scan.h`, 8 in `internal.h` and 15 in `packed.h`. The decoder has 31 in `z16.c`.
Each has a `cTree!` import.

The [directory scan](RegScript/Verifier/Programs/Batch.lean) generates
both the execution preflight and `rs_scan_decoded` from the same rules.
The latter reports a complete scan, an early marker or invalid framing.
[`scan_decoded_source`](RegScript/Verifier/Source/Batch.lean) checks the
generated tree. Review the public [co-signer wrapper](../interpreter/pages.c)
separately. A complete scan provides no execution verdict.

The verifier accepts only the declared leaf. The [two functions with debug callbacks](RegScript/Verifier/Source/Debug.lean)
are checked with `RS_STEP_DEBUG` both defined and absent. The execution proofs use
the ordinary build.

### Which functions come back as Lean programs?

Lean imports **126 generated verifier functions** and **31 compact
decoder functions** as typed [`Verifier.Program` records](RegScript/Verifier/IR.lean).
Six more verifier functions use [direct tree comparisons](RegScript/Extensions/Source.lean)
outside this recovery pass. The [coverage test](check_source_changes.py)
compares all 163 names with the functions found by Clang, counting an included definition
once. It counts the verifier and decoder separately because both
define `field`. The original generator determines the second check.

| Functions | What the kernel compares |
| --- | --- |
| [85 shared-language bodies](RegScript/Verifier/Recovery.lean) | Recovered records and independently normalized generator records, in order |
| [32 specialized helpers](RegScript/Verifier/Helpers.lean) | Typed trees projected from the recovered records and the actual inputs to the reader, memory, bank, charging and pricing proofs |
| [9 reduction helpers](RegScript/Verifier/Reduction.lean) | The two byte helpers, six loops and dispatcher recovered by Clang against their generated typed statements for each ABI |
| [31 compact Zstd functions](RegScript/Zstd/Recovery.lean) | Reconstructed trees and the decoder generators' trees under one shared `size_t` choice |

All four groups reproduce their imported trees. The 32 helpers use
separate source languages, so the comparison at the common boundary
is a tree equality. For example the local enum of `rs_deque_op`
retains all seven names in order. Explicit enumerator values are
outside this fragment. The compact decoder has [its own checks](#compact-zstd).

1. The [importer](RegScript/CSource/Clang/Import.lean) reads each
   preprocessed definition from the same Clang JSON frontend as `cTree!`.
   The [reader](RegScript/CSource/Clang/Verifier.lean) proposes a
   typed Lean program. The parser runs during elaboration. Each
   proposal must carry a kernel proof that projecting it reproduces
   every node of the imported tree.
2. For the 85 shared-language bodies, [normalization](RegScript/CSource/Clang/Canonical.lean) operates on
   the original Lean records independently of the parser and printer.
   It removes comments, disabled debug statements, grouping and
   initializer designators, keeps resolved array types and accounts for
   literal spelling and integer conversions. A single LP64 word ABI
   must explain the entire list.
3. [`normalize_preserves_trees`](RegScript/Verifier/Projection.lean)
   checks all 85 original generator trees against the normalized
   projections on both LP64 targets. This step does not import C.
   `Clang.Release.recovered` compares the ordered records and relates
   Clang's source trees directly to the original generators. Each
   record includes the result type, modifiers, function name,
   parameters and body.
4. The [release theorem](RegScript/Release.lean) `shared_layout`
   compares the two ABI choices retained by the verifier and decoder
   proofs. Both LP64 models take `size_t` to be `unsigned long`.
   With `uint64_t` defined as `unsigned long`, the decoder must use
   `SizeType.word`. With `unsigned long long`, it must use
   `SizeType.other`. A decoder-only proof can also use a 32-bit
   `size_t`. These checks concern the types reported by Clang.
   They leave alignment, pointer validity and binary layout to the
   platform.

For example, splitting `static inline walk_header` after the first
word puts `inline` in the function name. Joining those strings again
gives exactly the original Clang tag. The record equality fails
because it checks `static inline ` and `walk_header` separately.
This caught a bug in the first version of the reader.

### Does the kernel run the parser itself?

Yes. [`Clang.Release.declarations`](RegScript/CSource/Clang/Release.lean)
checks the actual input and output of `readDeclaration` for all
157 recovered functions and the alternate portable `floor_log2`.
For every record, the result must contain both its inline attribute
flag and its entire program. This checks the parser the importer
ran during elaboration, including its treatment of the last child.

`declarations_iff` proves the converse as well. Give the parser any
list of typed trees. It returns the complete list of release records
exactly when the input trees equal the imported trees in order.
This equality is on normalized Clang trees. Distinct source files
can produce identical trees, for example by changing a comment.
The separate generator check compares source bytes.

The [verifier round trip](RegScript/Verifier/Parsing.lean) parses
the generated trees in order. The result must be the 85 normalized
programs followed by the 32 specialized helper records. The
[decoder round trip](RegScript/Zstd/Parser.lean) checks the 31
decoder projections and proves the portable alternative separately.
The [value](RegScript/CSource/Value/Agreement.lean),
[hash](RegScript/CSource/Hash/Agreement.lean) and
[policy](RegScript/CSource/Policy/Agreement.lean) proofs also check
the individual handlers against name lookup on arbitrary trees.
Together they cover 34 of the 85 shared-language bodies.

| Parser group (includes shared headers) | Functions | Kernel checks |
| --- | ---: | --- |
| [`verify.c`](RegScript/CSource/Walk/Parser.lean) and `pages.c` | 41 | Four shared helpers, six program readers, [ten batch and scan functions](RegScript/CSource/Batch/Parser.lean) and twenty-one walk and entry functions |
| [`memory.c`](RegScript/CSource/Memory/Parser.lean) | 24 | [Twelve memory services](RegScript/CSource/Memory/Imports.lean), eleven deque operations and the cursor reader |
| [`workspace.c`](RegScript/CSource/Workspace/Parser.lean) | 5 | Workspace parser proofs matched to the five imported records |
| [`values.c`](RegScript/CSource/Value/Parser.lean) | 14 | Value operations, field readers and the base dispatcher |
| [`policy.c`](RegScript/CSource/Policy/Parser.lean) | 19 | Grouped ALU decoding, numeric, byte, curve, signature and timelock operations and their dispatcher |
| [`hash.c`](RegScript/CSource/Hash/Parser.lean) | 14 | Five pricing helpers and nine other functions |
| [`packed.h`](RegScript/Verifier/Reduction.lean) | 9 | Portable reduction helpers |

[`check_clang_table`](RegScript/CSource/Clang/Table.lean) creates
one proof per function and combines them into a proof for every
member of the list. A missing row fails the membership proof.
[`check_clang_read`](RegScript/CSource/Clang/Check.lean) supplies
`Eq.refl` for both premises of [`recover`](RegScript/CSource/Clang/Verifier.lean).
The kernel must reduce the parser to the expected record and its
rendering to the input tree. Checking the functions separately lets
Lean release temporary strings between declarations. The [ASCII
path](RegScript/CSource/Clang/Tags.lean) produces the same character
list as `String.toList` on every string.

These proofs start from the release trees supplied by Clang and
the JSON frontend. They leave preprocessing, the frontend and
JSON normalization in the trust boundary. Recovering every program
does not establish parser correctness for arbitrary C or the
meaning of a recovered operation. The execution proofs below
address that second question.

### Which release handlers still use printed C?

None of the verifier handlers in `RegScript.Release` uses
[`cHandlerLines!`](RegScript/CSourceFrontend.lean). The release also
has no `cFunction!` or `cMemoryFunction!` checks for verifier types.
The [compact Zstd frontend](RegScript/ZstdSource.lean) also uses
Clang JSON for declarations and tables. Older verifier fixtures
outside the release dependency graph and the [historical 4HALF
copy check](RegScript/FourHNativeCopy.lean) still use printed text.

The [declaration reader](RegScript/CSource/Clang/Declarations.lean)
follows a typedef to a tag using the Clang declaration ID within one
dump. For a named record it checks the identity of the definition,
including the required link to the forward declaration.
It checks field order, types and array dimensions for
the [driver and frame](RegScript/CSourceDriver.lean), [reader and span](RegScript/CSourceReaderCore.lean),
[machine and result](RegScript/CSourceCharge.lean),
[bank, routine and deque](RegScript/BankSource.lean),
[workspace and external callbacks](RegScript/Verifier/Source/Workspace.lean), and
[curve and host interface](RegScript/Verifier/Source/Policy.lean). Clang must
report four implicit `Outcome` members in order. For an explicit
opcode or limit, Lean requires a single `int` literal and checks it
against Clang's constant value. A [negative test](check_source_changes.py)
adds an extra reader field. Another exchanges two workspace fields.
Two more keep the numeric values unchanged
by assigning `WALK_MORE = 3` and writing `4000 * 1000` for the witness
limit. All four changes must fail. Physical offsets, padding and the
platform ABI remain assumptions.

### How does the verifier choose an opcode handler?

C can reuse a `static` function name in different translation units.
The [switch reader](RegScript/CSource/Dispatch/Switch.lean) uses
a [table](RegScript/CSource/Dispatch/Table.lean) of 85 [imported
functions](RegScript/Verifier/Imports.lean). Lean checks that the names
are distinct and lookup returns the corresponding program for each row.
[`Resolves`](RegScript/CSource/Dispatch/Resolution.lean) requires lookup
and parsing to return the same program. Its `select` operation applies
a decoder to the tree rebuilt from that program. The [lookup proof](RegScript/CSource/Dispatch/Lookup.lean)
relates this search to the parser on arbitrary trees. The 32 functions in the [separate helper
list](RegScript/Verifier/Helpers.lean) do not participate in that search.

For each of the 85 generators, [`generator_iff`](RegScript/CSource/Dispatch/Generator.lean)
lets a reviewer start with any typed tree. The kernel reader returns
the program stored under the generator's name if and only if that tree
equals the generator's projection for the release ABI. The proof uses
the whole list to establish that lookup succeeds, so a failed parse
and a missing name cannot satisfy the comparison.

`selectedTree` uses the generator's name to fetch the imported
program and takes its typed tree as executable input. The [public
wrappers](RegScript/CSource/Public/Code.lean) and [walk loop](RegScript/CSource/Walk/Code.lean)
use this path. Each interpreter still needs a separate argument for
the effects it assigns to that tree.

Consider the internal policy case `P_MOVE`. The wire selector is retired.
The internal handler reads the operand and writes its value without
another debit. Moving the case within the switch keeps that meaning.
Exchanging its label with `P_SIZE` would write the length instead.

The reader groups each sequence of case labels with all its statements.
It matches the complete group to exactly one supported action. The
[policy](RegScript/CSource/Dispatch/Policy.lean) and
[base and hash](RegScript/CSource/Dispatch/Base.lean) proofs then
rebuild each function, including the default return. `switch_projection`
checks both the generator and the function recovered from C against
an independent [declaration](RegScript/CSource/Dispatch/Switch.lean).
Dispatch takes a table carrying both checks.

The selector and destination are both unsigned. Exchanging their
positions in a declaration leaves the function type and every
statement intact. The caller still supplies the selector first.
The [mutation tests](check_source_changes.py) regenerate C with that
exchange in `rs_base_op`, `rs_hash_op` and `rs_policy_op`. Each import
agrees with its generator, then fails the declaration check.

Clang supplies each enum value from the header. `route_eq` compares
the selected action with the dispatch specification for all 256
internal policy IDs and both sets of 16 selectors. The [mutation tests](check_source_changes.py)
change `P_MOVE`, `OP_JOIN` and `OP_PATH` while leaving the statements
alone. Each change fails the routing proof. The meaning of an action
still depends on its individual interpreter and effects proofs.

### Can two opcodes in the same arm trade places?

`P_BOOLAND` and `P_BOOLOR` share one arm. Swapping their enum values
preserves the number of operands and the selected arm. With inputs
`true` and `false`, the swap changes the result from `false` to `true`
for internal policy ID `0x08`.

[`Test.label_value`](RegScript/CSource/Dispatch/Policy.lean)
looks up the label tested inside the arm in the case table imported
from `policy.c`. [`runArm`](RegScript/ReleasePolicy.lean) uses the
full C value to choose AND or OR. The same check covers the choice
between inline bytes and witness bytes and identifies the VERIFY
guard. The other unary case always inverts the input for NOT.
The [mutation tests](check_source_changes.py)
swap AND with OR and CONST with ARG. Each fails the label proof.

### How does the policy scanner know where to resume?

The [header](RegScript/CSourceReleaseHeader.lean) routes slices, products
and bank operations before testing for a
[reserved kind](RegScript/CSource/Header/Predicates.lean). The walk handles
IF separately. For an ordinary policy instruction it calls
[`scan_policy`](../interpreter/verify.c) with the reader positioned just
after the kind byte.

Lean [selects the imported function by name](RegScript/CSource/Header/PolicySwitch.lean)
and follows the nested case labels. A return ends the path. A break
continues at the final `rs_take` after the switch. The decoder rejects
fallthrough into another group. `index_eq` compares all 256 choices
with the [wire formats](RegScript/CSourceReleaseFrame.lean), including
the five additional word operations of the declared leaf.

The [evaluator](RegScript/CSource/Header/PolicyEval.lean) tracks which
locals have values and which reader the next call receives. A failed
read leaves no usable cursor. Only an INVALID return can finish that
path. [The path proofs](RegScript/CSource/Header/PolicyPaths.lean)
allow arbitrary reader replies. For example, `LOADCURVE` with width zero reads a
CompactSize ID. An unknown ID returns a success marker with the reader
past the entire ID.

[`execute_eq`](RegScript/CSource/Header/PolicyAgreement.lean) supplies
the actual byte, span, CompactSize and literal readers and proves
defined execution at every live offset. It compares the exact cursor
on completion and on a marker. The [caller](RegScript/CSource/Header/Results.lean)
discards the cursor on rejection and when propagating a marker.
Review the enum values supplied by Clang, the supported statement
forms and this handling of failed helper calls.

### How are policy operations checked?

The [policy inventory](RegScript/CSource/Policy/Agreement.lean)
has one lookup equivalence per function in `policy.c`. Each one
quantifies over arbitrary input trees. The right side requires
the kernel parser to return the program selected by name in the
release. The left side checks the following.

| Functions | What identifies the release body |
| --- | --- |
| Ten field readers | Re-emitting the recovered fields must reproduce every node in the tree. The release fields must also reconstruct the [generator](RegScript/Verifier/Programs/Policy.lean). |
| Five arithmetic routines | The full projected tree must match. The [interpreter](RegScript/CSource/Policy/Arithmetic.lean) takes the [parsed programs](RegScript/CSource/Policy/Code.lean) themselves as input. |
| `rs_policy_op` | The full tree must match under the release ABI. The [switch proof](RegScript/CSource/Dispatch/Policy.lean) checks the routes separately. |

The [inline operations](RegScript/CSource/Policy/Inline.lean)
read the fee arguments and Boolean expressions from the same
`rs_policy_op` declaration. The [physical evaluator](RegScript/CSource/Physical/Policy.lean)
uses the recovered `put_bool` and `write_word` implementations.
The fee proofs include the intermediate sum of two lengths, at
most 1,040 bytes. A literal must pass its 520-byte guard before
the conversion to `size_t`. The switch projection still determines
the order of the reader calls, debit and write.

For example, a key and a message are both `RsSpan` values. Swapping
them passes C type checking. The [callback decoder](RegScript/CSource/Policy/Schnorr.lean)
preserves which variable occupies each position. Regenerating
matching C with the wrong variable still fails `arguments`, which
requires key, signature and message in that order.

The two signed conversions and `timelock` retain the promoted type of
`SIGN_BIT`. The [reader](RegScript/CSource/Policy/Operands.lean) checks
the literal one and its shift. The [comparison](RegScript/CSource/Clang/WordHandler.lean)
uses that type throughout the body. The [source proofs](RegScript/Verifier/Source/Policy.lean)
cover both `unsigned long` and `unsigned long long` spellings. Release
lookup requires the same ABI as the rest of the verifier.

| C operation | What the Lean checks establish |
| --- | --- |
| [`truth`](RegScript/CSource/Policy/Truth.lean) and [`byteop`](RegScript/CSource/Policy/Bytes.lean) | [Packed truth](RegScript/CSourceValueOperations.lean) accepts any nonzero byte, including `0x80`. [Predicates](RegScript/ReleaseWords.lean) write eight-byte zero or one. The separate flat-script proof uses the sign mask. The [byte proof](RegScript/CSourceValueOperations.lean) equates the common prefix and suffix loops with zero extension. Dispatch covers both truth tests and byte operations on spans up to 520 bytes. |
| [`script_number`](RegScript/CSource/Policy/Number.lean) and [`encode_script_number`](RegScript/CSource/Policy/Encode.lean) | The [reader](RegScript/CSourcePolicyExecNumber.lean) uses at most eight magnitude bytes and shifts by less than 64 bits. The [writer](RegScript/CSourcePolicyExecWord.lean) reserves space for a possible sign byte. |
| [`word_boundary`](RegScript/CSource/Policy/Boundary.lean) | Clang represents the encoder's output parameter as a pointer. The [caller proof](RegScript/CSource/Policy/Conversions.lean) checks that its actual nine-byte array holds every signed or CompactSize output. |
| [`timelock`](RegScript/CSource/Policy/Timelock.lean) | [Execution](RegScript/CSourceTimelockValue.lean) uses the decoded number width, time threshold and sequence fields. Both shift counts are below 32. |
| [`load_curve`](RegScript/CSource/Policy/Load.lean) and [`schnorr`](RegScript/CSource/Policy/Schnorr.lean) | The explicit descriptor occupies at most 397 bytes. Both work estimates fit before the named overrides. The [provider contract](RegScript/CSourceCurves.lean) specifies what the host must return on reachable calls. |

### Can EQUAL compare bytes after the first input goes stale?

The [two-input proof](RegScript/CSource/Physical/Pair.lean) keeps the
first operand as a span while reading the second. A bank read may
charge the machine and change its counters. It preserves the register
cells and the mapping from bank slots to bytes. `operand_retained`
uses those facts to show that the first span stays live and resolves
to exactly the bytes it named before the second read.

The same proof covers the operand reads in `JOIN_BITS` and binary
byte operations. In [`VERIFY_EQUAL`](RegScript/CSource/Physical/Compare.lean)
the first span comes from a register. The [right operand](RegScript/ReleaseEqualFields.lean)
uses tags below 128 for selectors and tags 128 through 254 for
literals of length 0 through 126. Only tag 255 reads a length byte.
The [bounded reader](RegScript/CSource/Value/EqualFields.lean) rejects
escaped lengths below 127 during scanning. All three execution paths
preserve the first span and bound the longer span for the fee calculation.

[`compare_eq`](RegScript/CSource/Policy/Inline.lean) interprets the
short-circuit expression in `P_EQUAL`. The interpreter deliberately
refuses a zero-length `memcmp` and any comparison beyond either span.
Different lengths return false before the call. Equal empty inputs
return true without dereferencing either pointer. For equal nonzero
lengths the requested prefixes are the whole operands. This source
model uses the C library contract that `memcmp` returns zero exactly
when all requested bytes match. The [RV64 comparison proof](sail/Libc/Compare.lean)
establishes that property for the linked assembly.

### Which curve reaches the signature callback?

The [physical machine](RegScript/CSource/Physical/Effects.lean) stores
the same three pieces of information as `RsCurve`. A named identifier
selects the width from the [imported load handler](RegScript/CSource/Policy/Load.lean).
An explicit curve stores tag `-1`, the width and the descriptor starting
with the width byte. The [initial record](RegScript/CSource/Physical/Curve.lean)
uses identifier one and width 66, as checked by the
[initializer reader](RegScript/CSource/Declared/Plan.lean).

The VM domain omits the named width and the leading byte of an explicit
descriptor. `StoredCurve.canonical` requires projecting to a VM domain
and reconstructing the argument to recover both. Swapping the named
widths would preserve the domain but violate this invariant.

The [physical signature action](RegScript/CSource/Physical/Policy.lean)
uses the stored argument for the length checks, work estimate and call.
The [host adapter](RegScript/CSourceReleaseCurve.lean) derives the
domain from the supplied argument. A failed callback aborts execution.
A completed check can return a false signature verdict. For
`BIP340SCHNORRVERIFY`, the [release proofs](RegScript/ReleasePolicy.lean)
separate an absent verdict from a false one. They connect the eight-byte
little-endian comparison with the exact predicate word and show that either
a literal or a register expectation leaves the state unchanged on a match.
The [symbolic proof](RegScript/Nano/Symbolic/Schnorr.lean) enforces the
same test in the accepting path condition.

The [work proofs](RegScript/CSource/Policy/Work.lean) connect these
prices to the imported `units` helper on both 32-bit and 64-bit
`size_t`. An explicit curve descriptor costs at most 374 ticks even when the
domain callback rejects it. The signature price uses two different
rounding widths, four and eight bytes, before the named overrides.

These are handwritten interpretations of restricted statement patterns.
Review them against the C for short-circuit evaluation, object lifetimes
and the effect of each store. Neither a matching tree nor a callback
signature proves that a host implementation meets its contract.

### Can two incorrect byte orders still round trip?

Yes. For example, encoding `0x1234` into a two-byte little-endian
buffer should write `34 12`. Swapping both traversal orders writes
`12 34` and reads it back as `0x1234`. The round trip succeeds, but
another implementation would read `0x3412`.

The [unsigned readers](RegScript/CSource/Policy/Unsigned.lean)
recover the shift and both branches of the address expression.
`read_unsigned` shifts the accumulated word left, so it visits the
most significant byte first. `encode_unsigned` stores the low byte
before shifting right. Each inverse proof covers both traversals
and every admitted shift below 64. The [mutation test](check_source_changes.py)
reverses both traversals together. It checks that each release
layout proof fails independently.

[Execution](RegScript/CSource/Policy/WordBytes.lean) uses those
recovered settings. For each iteration `i < n`, `address_bounds`
justifies both subtractions in `n - 1 - i`. `fill_outside` proves
that even a partial write leaves every byte at or beyond `n`
unchanged. `write_eq` computes the whole requested prefix from an
arbitrary initial buffer. The caller remains responsible for the
actual allocation and for supplying a valid span.

### Where does the arithmetic interpreter get its operands?

The [five records](RegScript/CSource/Policy/Code.lean) come from
`numeric_operand`, `write_word`, `put_bool`, `product_high` and
`arithmetic`. Each carries a proof that the imported source parses
to that record and that release lookup selects it by name.
The [evaluator](RegScript/CSource/Policy/Arithmetic.lean) selects
the unsigned comparison for declared memory and evaluates the
explicit 32-bit truncations in the high product. `execute_eq`
covers all 256 selectors, failed services and aliased destinations.

Register and bank operands require eight bytes. The fixed loop lets
Clang combine the eight byte accesses into one unaligned load where
supported. [`readFixed_eq`](RegScript/CSource/Policy/WordBytes.lean)
proves that the recovered shifts and loads give the little-endian
word. Zero selectors skip the load. A small literal or loop ordinal
requires exactly one byte.

The [packed product proof](RegScript/ReleaseProduct.lean) uses the
same operand reader, high product and word writer. It proves that
both carries in `MULADD` produce the exact unsigned result and that
the source model and release handler write identical words in
high-then-low order. The [source checks](RegScript/Verifier/Source/Policy.lean)
compare the typed bodies of `rs_packed_product` and `rs_accumulate`
with the Clang imports. The order of calls and the carry operations
in the model are specified by hand.

### Can a value reader lose information about the code?

Each of the eight helper readers in `values.c` first checks its own
statement patterns. It then [rebuilds the entire typed tree](RegScript/CSource/Clang/Inverse.lean)
from the recovered fields. Even a cast or a variable reference that
plays no role in the returned record has to match. For `JOIN_BITS`
the [reader](RegScript/CSource/Value/JoinBits.lean) also returns
the type of `UINT64_MAX`. Otherwise `unsigned long` and `unsigned
long long` could produce the same record from two distinct trees.

Take [`VERIFY_EQUAL`](RegScript/CSource/Value/Compare.lean). Both
`a > b ? a : b` and `b > a ? b : a` compute the greater length.
The reader preserves both comparison operands and both result arms.
It can therefore recover which expression was used. The execution
proof then shows that the release expression charges for the greater
length. Changing only the first result arm to `b` would charge for
`b` on both branches. The [mutation test](check_source_changes.py)
regenerates matching C for that change and checks that `measured_eq`
fails.

Three checks answer different questions.

* `decode_iff` characterizes every input tree for a given record in
  the reader's grammar. The hypotheses specify the [admitted
  literals](RegScript/CSource/Value/Operands.lean). Passing the grammar
  alone gives no bounds or cost guarantee for an edited program.
* `emitted` proves that rebuilding the record read from the release
  yields the exact [generator program](RegScript/Verifier/Programs/Value.lean).
* `release_iff` compares the specialized reader with the general
  parser on any input tree. The parser must return the program found
  under the function's name in the whole verifier. The proof also
  checks that this lookup succeeds. The [dispatcher](RegScript/CSource/Dispatch/Base.lean)
  has a separate switch reconstruction and a check of all 16 routes.

### How much of a hash handler can the reader reconstruct?

The [nine checks for `hash.c`](RegScript/CSource/Hash/Agreement.lean)
cover the functions outside the five pricing helpers. For any input
tree, recovering the release fields is equivalent to the kernel parser
returning the program selected by [name](RegScript/CSource/Dispatch/Agreement.lean).
For the two fixed bodies, `digest` and `rs_hash_op`, the check compares
the entire generated tree directly.

The other seven readers reconstruct the typed body from the recovered
fields. The length loop, vector handler, two integer helpers and
portable digest loop have inverse proofs parameterized by the admitted
literals. For `chain` and `path`, the equivalences
use the [release records](RegScript/Verifier/Programs/Hash.lean).
Any successful read must reproduce the input tree. The proofs do
not assume that an arbitrary record would make valid C.

Two details matter when reviewing the [records](RegScript/Verifier/Programs/HashSpec.lean).

* `CHAIN` keeps the two subtraction operands and both calls' argument
  orders. A C type check alone would allow a swap of unsigned words.
* `PATH` recovers the type of `UINT64_MAX` in the index check. Both
  supported types round trip. Release lookup uses the ABI recovered
  for the whole verifier.

### What happens when an integer is too wide?

The two readers share a loop and have different callers.

| Caller | C reader | Result |
| --- | --- | --- |
| [`JOIN_BITS`](RegScript/ReleaseFieldOps.lean) | `read_uint` | The caller checks both lengths first. The reader returns the low 64 bits, which contain the entire value for these inputs. |
| [`CHAIN` and `PATH`](RegScript/ReleaseOrdinary.lean) | `read_integer` | The reader tests the length before its first store. More than eight bytes returns false and leaves the output untouched. An empty span succeeds and stores zero. |

The [loop interpreter](RegScript/CSource/Value/ReadLoop.lean)
evaluates the parsed expressions for the initializer, loop test,
byte load, shift, OR, assignment, increment and return. A missing
output store is different from a store of zero. An invalid load,
unsupported operation or exhausted loop budget makes evaluation
fail, distinct from returning false.

The [execution proofs](RegScript/CSource/Value/ReadProgram.lean)
start with the general parser on the two imported Clang trees.
The resulting programs equal the named entries in the dispatch
table. After executing the first `i` iterations, the remaining
iterations fold exactly the suffix starting at `i`. The proof
checks every index, the final false loop test and the absence of
wraparound in the index increment. The output may wrap as a 64-bit
unsigned word. The [arithmetic proof](RegScript/CSource/Value/Read.lean)
rules that out for inputs of at most eight bytes.

This relies on a backed span with a length representable by a
64-bit `size_t` and, for the checked reader, a separate writable
output cell. The release interpreter rejects lengths outside that
domain before converting them to `size_t`.

### Can the integer writers overwrite neighboring bytes?

Both functions store the low byte before shifting. In `put_be` the
store uses `bytes[--width]`. In `write_uint` the counter `i` descends
from `width` to one. `REDUCE` writes slot `width - i` in little-endian
order. `JOIN_BITS` writes slot `i - 1` in big-endian order. The
[loop reader](RegScript/CSource/Value/WriteLoop.lean) checks the
index expressions and the selected order on the recovered programs.

For any initial buffer with enough room, `fill_eq` and `fillLeft_eq`
prove that the first `width` bytes hold the low bytes in the selected
order and the entire suffix is unchanged. The induction tracks the unconsumed high bits
and checks the index before each store. A zero width performs no
store in this loop.

The [caller proofs](RegScript/CSource/Value/WriteProgram.lean)
distinguish the two contracts.

* `write_uint` rejects widths outside 1 through 8 before entering
  the loop. A nonzero remainder after the loop prevents the call to
  `rs_write_value`. On success the outgoing span is independent of
  every initial scratch byte. The [release handlers](RegScript/ReleaseFieldOps.lean)
  use that span for `JOIN_BITS` and `REDUCE`. Destination writes
  are a separate operation.
* `put_be` writes into its caller's buffer. `PATH` supplies the
  eight-byte bound for the [initial leaf](RegScript/ReleaseHashRounds.lean)
  and for [every parent](RegScript/CSource/Hash/PathRounds.lean).
  The former uses the original index. Each parent shifts it before
  serializing the address.

### How do value and hash operations reach execution?

For each handler, compare the generated Lean program with the typed
Clang import in [the value checks](RegScript/Verifier/Source/Value.lean) or
[the hash checks](RegScript/Verifier/Source/Hash.lean). The `round_trip` lemmas show
that decoding either tree yields the same rules. A second argument
connects those rules to the executable specification. Follow the
`fromC` branches in [ordinary execution](RegScript/ReleaseOrdinary.lean)
and the proof of `sourceOrdinary_eq`.

The [active wire decoder](RegScript/Extensions/Packing.lean) first
determines the physical operand span. Execution expands short fields
into the operands used by the handlers below. It rejects a longer form
when the short form is required. The [release checks](CheckSailRelease.lean)
relate this expansion to the linked readers for SIGHASH, SLICE, DIGITS,
REDUCE, JOIN_BITS, PATH, CHAIN and Schnorr verification.

* The [constant decoder](RegScript/ReleaseConstantFields.lean)
  distinguishes inline CompactSize data from the internal string ID.
  On the wire, `2D ff` signals SUCCESS and SPECSTR uses family D.
  The [bounded reader](RegScript/CSource/Value/ConstantFields.lean)
  preserves the exact operand bytes and suffix. The [compiled reader](RegScript/Nano/Program/ConstantShape.lean)
  checks the entire ID before reporting a marker. The [mounted proofs](RegScript/Nano/Mounted/Literal.lean)
  cover ordinary constants, the seven assigned IDs and witness arguments.
  The [string table proof](RegScript/CSource/Value/ConstantTags.lean)
  reads the static initializer in the [checked C body](RegScript/Verifier/Source/PackedWalk.lean).
  The kernel checks the first six rows against the SHA256 digests of
  the tag names in ID order. It checks the last row against the raw
  SLH-DSA prefix, including its mode byte and context length.
  The [execution checks](RegScript/ExecutionExamples.lean) exercise
  literal lengths through 520 and assigned IDs in main and a routine.
  The [directory scan](RegScript/CSource/Directory/Preflight.lean)
  checks all declared ranges before inspecting any routine body.
  The first malformed instruction or marker ends the scan. A marker
  retains the entry and directory charges, skips the remaining
  routines and main, and bypasses witness exhaustion. The
  [mounted scan](RegScript/Nano/Mounted/Directory.lean) proves the same
  stopping rule for the bounded record table. Only a complete scan
  needs to supply a main instruction table to the execution pass.
* The [shortest SLICE](sail/WalkSliceScan.lean) uses two operand bytes.
  The [base SLICE scanner](RegScript/CSource/Value/SliceFields.lean)
  advances a bounded reader by three or four bytes for the other forms.
  The [field decoder](RegScript/ReleaseSliceFields.lean) checks width
  minimality and proves that the long program encoding recovers its
  22-bit start and 10-bit length. The [compiled scanner](RegScript/Nano/Program/CompiledScan.lean)
  checks the short form. The [extended form checks](RegScript/Nano/Program/SliceShape.lean)
  run in the contextual reader. The [release interpreter](RegScript/ReleaseSliceExecution.lean)
  uses the same field decoder for execution. Main and routines read
  PROGRAM at absolute offsets in the decoded leaf. The [read schedule](RegScript/ExecutionRange.lean)
  visits the instruction before the source range. The [mounted circuit](RegScript/Nano/Walk/Fields.lean)
  reads the authenticated decoded length before copying program bytes.
  [Execution checks](RegScript/Nano/Walk/FieldsChecks.lean) compare
  the resulting register and balance against the release interpreter.
  The [mounted instruction proof](RegScript/Nano/Values/SliceAtom.lean)
  covers short and extended slices under the admitted frame and
  positioning invariants. [Program reads](RegScript/Nano/Values/ProgramSlice.lean)
  require the directory input and retained envelope to describe the
  same decoded leaf. [Evaluation](RegScript/Nano/Values/SliceValue.lean)
  checks ordinal selection, charging, bounds and the destination write.
* [`field`](RegScript/CSource/Value/Field.lean) reads the next byte
  only for a spanning field. For widths 1 through 8, the proof derives
  both address and shift bounds from the field fitting the input.
  [`DIGITS`](RegScript/CSource/Value/Digits.lean) and
  [`SLICE`](RegScript/CSource/Value/Slice.lean) use this reader.
* [`DIGITS`](RegScript/CSource/Physical/Digits.lean) uses two packed
  bytes and the bit offset. The short register form implies offset zero. The
  [field proof](RegScript/ReleaseDigitFields.lean) relates big-endian
  decoding to bytewise extraction and bounds the width and count.
  The [mounted plan](RegScript/Nano/Values/DigitsAtom.lean) and the
  physical action share this decoder. The bytewise identity does
  not independently derive the decoder from the native helper.
  The debit charges one tick per output digit.
  [`Source.consume`](RegScript/CSource/Physical/Consume.lean) proves
  that the later load sees the same bytes, even if the destination
  will overwrite them. The [digit loop](RegScript/CSource/Value/DigitLoop.lean)
  and [slice stores](RegScript/CSource/Value/SliceOutput.lean) start
  from arbitrary scratch bytes. Each returns exactly the initialized
  prefix and preserves the rest of the buffer. A zero-length byte
  slice skips both pointer calculations.
* The [physical SLICE action](RegScript/CSource/Physical/Slice.lean)
  pays for the output before loading the scalar input. PROGRAM reads
  bypass scalar scratch and write the bounded subrange directly.
  Both sides of the refinement share the Lean decoder and offset
  calculation. This proof does not independently derive those steps
  from the native execution helper.
* Short L1 broadcasts encode the literal and width in one byte.
  The [base `REDUCE` scanner](RegScript/CSource/Value/ReductionFields.lean)
  agrees with the [release parser](RegScript/ReleaseReductionFields.lean)
  on both selectors and the mode byte. Truncation fails before a reserved
  mode can signal success. The
  [execution model](RegScript/CSource/Physical/Reduction.lean) selects a
  broadcast byte or a second operand of equal length. The
  [handler proof](RegScript/CSource/Value/Reduction.lean) checks the
  imported dispatch and flag decoding. The physical and release
  models share the reduction arithmetic. The
  [output proof](RegScript/ReleaseReductionOutput.lean) establishes
  checked serialization of the bounded result. The [source check](RegScript/Verifier/Reduction.lean)
  compares all six generated loops, both byte helpers and the dispatcher
  to the recovered Clang trees. The [arithmetic proof](RegScript/ReleaseReduction.lean)
  bounds every accumulator and proves the L1 fold splits at 16 bytes.
  Compiler vectorization remains outside these proofs. [Native tests](../interpreter/packed_test.c)
  compare every mode and both operand forms with independent running
  totals at lengths 0 through 520, including unaligned inputs.
* [`JOIN_BITS`](RegScript/CSource/Value/JoinBits.lean) reads both
  selector bytes and the shift byte. Their high bits encode the
  output width minus one. The low seven bits of each field give
  the selectors and shift. A shift above 64 or an input longer
  than eight bytes rejects. The linked [shift proof](sail/ExecJoinBitsShift.lean)
  handles the boundary at 64 separately.
* [`PACKCOMPACT`](RegScript/CSource/Policy/Conversions.lean) charges
  for the encoded output. The `compact_buffer` proof bounds it by
  nine bytes. The 64-bit `units` calculation therefore agrees with
  the wire charge even when the ninth byte adds a second tick.
* [`JOIN`](RegScript/CSource/Value/Join.lean) starts with arbitrary
  scratch bytes. `fill` proves that each copy preserves the remaining
  suffix. The returned prefix is exactly the concatenation.
  [Execution](RegScript/ReleaseOrdinary.lean) uses the 520-byte guard
  to justify the 64-bit fee calculation with the recovered divisor.
  The [segment sum bound](RegScript/CSource/Value/Segments.lean) applies
  before the final size check. [Physical segment reads](RegScript/CSource/Memory/SegmentSize.lean)
  return at most 64 spans of at most 520 bytes each. A plural selector
  takes its values from live bank slots. Every partial sum is at most
  33,280 bytes, leaving room to add the two `CHAIN` fields in `size_t`.
* The [active vector handlers](RegScript/CSource/Physical/ActiveVectors.lean)
  interpret packed SHA256STREAM and JOIN fields. The earlier
  [HASH handler](RegScript/CSource/Hash/VectorCode.lean) and
  [CHAIN](RegScript/CSource/Hash/Chain.lean) use the imported
  `total_length` loop. See the
  [execution and callback proofs](#what-do-hash-and-chain-read).
* [`PATH` admission](RegScript/CSource/Hash/PathInput.lean) checks
  the index before reading the node or siblings. The [bounds proof](RegScript/CSource/Hash/PathBounds.lean)
  derives the index limit from the C shift for all eight address
  widths. At height `h`, the sibling spans bytes `(h - 1) * size`
  through `h * size - 1` of the bulk read. The [loop decoder](RegScript/CSource/Hash/Path.lean)
  supplies the child order and address shift. The [round proof](RegScript/CSource/Hash/PathRounds.lean)
  relates this read to fetching one sibling per level, including
  when a digest fails.

These importers use `-D_FORTIFY_SOURCE=0`. The proofs cover the
ordinary memory calls in that configuration. Platform replacements
such as `__builtin___memcpy_chk` need separate justification. The
decoders are handwritten. They recognize fixed sequences of typed
statements, extract operands and reject unexpected shapes. Review
the interpretation of each sequence, the memory preconditions and
the [host interface](RegScript/CSource/Hash/Digest.lean).

### What runs directly from the imported verifier?

Start with [the public entry theorems](RegScript/CSource/Public/Release.lean).
For the declared leaf they compare execution of the imported public
functions, including their call to `verify_input`, with the executable
interpreter. They cover the success bit, caller-visible balance and
all five receipt fields. The output pointer can be absent. A missing
pooled balance rejects before the call. An unsupported operation has
no derivation, so it cannot discharge a theorem about C rejection.

| Stage | Source of behavior | Independent check |
| --- | --- | --- |
| [Public wrappers](RegScript/CSource/Public/Control.lean) | Interpret typed loads, stores, conditions, calls and returns on [disjoint objects](RegScript/CSource/Public/Values.lean). | [Call and return proofs](RegScript/CSource/Public/Entries.lean) quantify over arbitrary replies, including a failure with a nonzero temporary receipt. |
| [Witness sizing](RegScript/CSource/Witness/Start.lean) | Read the parameter order, guards and [loop](RegScript/CSource/Witness/Loop.lean) from [Clang's tree](RegScript/CSourceVerifierInput.lean). Check original spans before substituting the transmitted length of item 1. | [Induction over the spans](RegScript/CSource/Witness/Size.lean) gives the exact CompactSize sum and bounds every prefix. |
| [Leaf selection](RegScript/CSource/Witness/Authenticate.lean) | Interpret short-circuit [loads and tests](RegScript/CSource/Witness/Operands.lean) and the three actual span arguments to the authenticator. | [Predicate proofs](RegScript/CSource/Witness/Tests.lean) cover empty spans, version tags, pooled expansion and the tick cap. |
| [Declared driver](RegScript/CSource/Declared/Run.lean) | [Decode](RegScript/CSource/Declared/Plan.lean) the initializer and helper calls. Evaluate the stream, reservation, debit and deque arguments. Execute the [finalizer test and result store](RegScript/CSource/Declared/Return.lean). | [Agreement](RegScript/CSource/Declared/Agreement.lean) holds for every body and host reply. The release theorem instantiates the body with the physical machine. |

[`driver_round_trip`](RegScript/CSource/Public/Model.lean) compares
the generated program's tree projection and the Clang import for
both wrappers together with their callee, for arbitrary service
replies. The [mutation test](check_source_changes.py) regenerates
matching C and Lean trees after changes to the verifier. The tree
comparisons must succeed. The test then checks for failures in the
named theorems when Lean checks the changed program.

| Change to the generation program | Proof that must fail |
| --- | --- |
| Refund one tick on failure | `pooled_source` |
| Apply the wire length to the stream instead of the program | `steps` |
| Exchange the program and control arguments to authentication | `callback` |
| Divide the entry charge by four instead of eight | `invoke_eq` |
| Initialize the reservation total to one | `Reserve.run_eq` |
| Use the declaration bit as the bank mask | `plan_eq` |
| Accept an invalid scan in place of a success marker | `scan_eq` |
| Copy a routine from two positions back | `DequeRoutines.lookback_eq` |
| Reserve only one length byte in a variable-width slot | `DequeBanks.fields` |
| Allocate only when an array exceeds the reserve | `owns_eq` |
| Replace `calloc` with `malloc` for a live array | `allocate_eq` |
| Store `RS_WORKSPACE_OK` after a failed bank allocation | `Workspace.bankError_eq` |
| Pass `storage` to `free` even when the workspace owns it | `DequeControl.release_eq` |
| Start reading at byte one | `Walk.initial_eq` |
| Continue the main loop on `COMPLETE` | `Walk.driver_eq` |
| Restore the reader limit from the frame's resume position | `Walk.body_eq` |
| Use a postfix decrement for the remaining visits | `Repeat.IR.last` |
| Exchange the source and destination of the ordinal increment | `Repeat.IR.revisit` |
| Shift by three bits to select the opcode family | `HeaderDispatch.split_eq` |
| Reverse the REPEAT and POLICY comparisons | `HeaderDispatch.repeat_eq` and `policy_eq` |
| Change the header offset, register width check or cache reset | `sighash_source` |
| Change the expected cache stores | `Sighash.select_site_source` |
| Change the fallback marker from `0xcf` to `0xce` | `HeaderDispatch.marker_eq` |
| Debit two ticks for dispatch | `HeaderDispatch.paid_eq` |
| Skip the vector prefix twice and ignore the count | `BaseScan.vector_order` |
| Remove the zero-round guard from `declared_chain_work` | `declared_chain_safe` |
| Read four bytes for `OP_PATH` | `BaseScan.widths` |
| Return a success marker after a failed base read | `BaseScan.result_eq` |
| Read the restore header as a batch | `HeaderBatch.allows_eq` |
| Return INVALID after a successful batch | `HeaderBatch.result_eq` |
| Subtract the declared cursor count from the running total | `BatchPeak.update_eq` |
| Shift an encoded age delta by two bits | `change_eq` and `delta_eq` |
| Count a batch dispatch before paying for it | `dispatch_eq` |
| Charge for argument copies in units of four bytes | `loadArgument_eq` |
| Fill the age array with byte `01` at entry | `cursorFill_eq` |
| Admit a direct call with ID equal to the routine count | `HeaderInvoke.outside_eq` |
| Replace the configured page tracker with a null pointer | `run_deque_main_source` |
| Allow a call to its own stored body | `batch_visit_source` |
| Return INVALID after a successful call | `HeaderInvoke.result_eq` |
| Reject every bank destination except the reserved one | `HeaderBank.allowed` |
| Exchange bank kind and destination | `HeaderBank.arguments_eq` |
| Report a successful bank scan as invalid | `HeaderBank.result_eq` |
| Exchange base opcode and destination | `HeaderOrdinary.base_args` |
| Exchange policy kind and destination | `HeaderOrdinary.policy_args` |
| Use OR between the CONST length read and payload skip | `PolicyScan.literal` |
| Multiply the LOADCURVE width by five | `PolicyScan.curve` |
| Give three-operand instructions two operands | `PolicyScan.fixed` |
| Return COMPLETE for an unknown policy kind | `PolicyScan.marker` |
| Admit one more repeat frame | `HeaderControl.loop_limit` |
| Admit one more IF frame | `HeaderControl.branch_limit` |
| Reject a repeat whose body ends exactly at the reader limit | `HeaderControl.too_long` |
| Charge for the last ordinal in place of the body length | `HeaderControl.charge_eq` |
| Exchange repeat length and last ordinal | `HeaderControl.loop_args` |
| Exchange the two IF arm sizes | `HeaderControl.branch_args` |
| Use `0xfe` as the scan age escape | `HeaderBankRead.fields` |
| Use `0xfe` as the execution age escape | `DeclaredBankOps.age_eq` |
| Mask the short bank ID with 8 | `DeclaredBankOps.address_eq` |
| Exchange the shifts by 24 and 8 in `COUNT` | `DeclaredBankOps.countWord_eq` |
| Charge one unit per four bytes for moved bank values | `DeclaredBankOps.bankOp_eq` |
| Send exact-width values to the external provider | `CellWrite.resident_replaces` and `call_eq` |
| Exclude `0x80` from plural selectors | `MemoryServices.append_eq` |
| Charge for four spans per unit | `MemoryServices.segmentList_eq` |
| Load and increment before checking for end of input | `CursorIR.byte_eq` |
| Advance the span cursor before borrowing the prefix | `CursorIR.span_eq` |
| Omit the output store on a noncanonical CompactSize read | `CompactIR.long_eq` |
| Save the Zstd input pointer after advancing it | `Zstd.Native.take_cursor` |
| Start a repeat scan with zero visits | `FrameRepeat.IR.scan` |
| Omit the extra visit for ordinal zero | `FrameRepeat.IR.active` |
| Reject a true arm ending at the reader limit | `FrameBranch.IR.yes_fits` |
| Reject a false arm ending at the reader limit | `FrameBranch.IR.no_fits` |
| Require one byte for a register condition | `FrameBranch.IR.packedCondition_eq` |
| Exchange the selected arm limits | `FrameBranch.IR.install_eq` |
| Keep the smallest IF depth seen during the routine scan | `RoutineScan.branch_eq` |
| Add loop depth when computing the number of IF frames | `RoutineScan.conditionals_eq` |
| Admit one more call than the return stack can hold | `RoutineCall.available` |
| Use the repeat limit for IF frames | `RoutineCall.allows_eq` |
| Shift the word reader by four bits and cap hash indices at four bytes | `WordRead.byte_step` and `shared` |
| Shift the word writer by four bits and the address writer by one | `WordWrite.shared` and `byte_step` |
| Read the same byte twice in a spanning field | `ValueField.geometry` |
| Count only four bits of each input byte | `ValueDigits.bounds` |
| Charge a slice in units of four bytes | `ValueSlice.charge` |
| Reject the 64-bit join shift | `ValueJoin.fields` |
| Start the first segment copy at byte one | `ValueConcat.initial` |
| Halve the unit width and charge only the right operand | `VerifyEqual.width` and `measured_eq` |
| Change the signature hash charge, slot mapping and output length | `Sighash.charge`, `slot_ranges` and `digest_width` |
| Start the segment total at one and cap vector preimages at 64 bytes | `HashVector.initial` and `limits` |
| Initialize the first counter byte to one | `ChainRound.layout` |
| Allow 64 prefix spans before appending two more | `HashChain.layout` |
| Reduce the depth mask, hash five leaf spans and shift the index twice | `HashPath.inputs`, `first` and `rounds` |
| Reverse both unsigned byte traversals | `UnsignedWord.read_layout` and `write_layout` |
| Return false when a nonzero byte is found | `PolicyTruth.decoded` and `round_trip` |
| Change the AND suffix fill, reverse offset and XOR operator | `PolicyBytes.padding`, `reversed` and `operators` |
| Shift by four bits when reading or writing a signed number | `ScriptNumber.geometry` and `ScriptEncode.layout` |
| Change the timelock input width, threshold and sequence shift | `PolicyLock.number`, `boundary` and `fields` |
| Read five explicit fields | `Curves.loading_eq` |
| Pass the message as the key, accept eight message bytes and change a named price | `Curves.arguments`, `widths` and `prices` |
| Widen the narrow load and remove a conversion format | `WordBoundary.load_width` and `format_limit` |

The [four public entry proofs](RegScript/CSource/Public/Release.lean)
select `rs_verify` or `rs_verify_pooled` and their callee `verify_input`
from the recovered program table. The [entry lemmas](RegScript/CSource/Public/Code.lean)
identify those trees with the individual Clang imports. The release
build checks each proof's dependencies, including its own wrapper,
the common callee, the [walk step evaluator](RegScript/CSource/Walk/Evaluation.lean)
and the [frame helpers and routine calls](#what-happens-at-a-frame-boundary).
A separately compiled lemma cannot satisfy this check. Each entry
proof has to use it, directly or through other proofs.

The source path takes raw witness items. Only the comparison proof
uses [`unpack`](RegScript/CSourceReleasePublic.lean) to recover the
specification's input record. The [shared control check](RegScript/CSource/Public/Branch.lean)
rejects every header except `0xdb` in both entry points. The comparison
includes historical headers, malformed counts and missing annex bytes. In standalone mode the
program itself contributes to the physical count, so the specification's
expansion bound follows even though C skips that test.

This interpretation is specialized to the imported LP64 fragment.
Review the normalization of casts, positional structure fields and
the mappings of exact statement patterns to operations. It assumes
backed, disjoint objects, a callable verifier, immutable witness bytes
and sufficient resident workspace. In `imported_pooled` and
`imported_standalone` the host supplies authentication and finalization
replies. Those results omit host and workspace side effects.
The [byte cursor](RegScript/CSourceReaderCore.lean),
[ULEB reader](RegScript/Header.lean) and [debit](RegScript/CSourceCharge.lean)
execute operations recovered from their own trees. The wrapper proof
uses their specifications and the [deque driver](RegScript/CSource/Physical/Body.lean)
through helper calls. The interpretation of each operation and its
memory effects still needs review. This proof stops at the source level.

### Can a discarded load still fault?

Yes. Equal receipts alone cannot justify discarding a read. For example,
`uint8_t ignored = *p` still needs a valid byte at `p`. The release
has several checks for this case.

* [`Clang.Access.release`](RegScript/CSource/Clang/Access.lean) runs a
  static check on every declaration recovered by the release importer,
  including the portable decoder alternative. It visits both arms of a
  branch, call arguments, loop bodies and local initializers. It checks
  operators, direct callee names, callback fields and the bases of
  dereferences, subscripts and pointer members. The walker can call
  `rs_extension` and `rs_initial_state` with their declared signatures.
  The CHAIN reader can invoke the `release_reads` callback on external
  cells. This check does not resolve calls across translation units.
  Only `rs_packed_alu` may reference the two ALU tables as globals.
  The [coverage check](check_source_changes.py) compares both Clang
  initializers with the [selector generator](../demo/register_alu.py).
  An initialized local needs a later reference in scope. A reference
  inside `sizeof` does not count.
  A later assignment can count, so this rule checks references to
  the name. It cannot establish how the program uses the value.
* [`CellWrite.ignored_load`](RegScript/CSource/Physical/ReadDefined.lean)
  proves that discarding the result of a checked byte load succeeds
  exactly when the pointer is present and its offset lies strictly
  inside the allocation. The empty span case executes no loads.
  A null or one-past byte load gives an outer `none`. For operations
  that can reject, `some none` means the operation returned a rejection.

[`pooled_defined` and `standalone_defined`](RegScript/CSource/Public/Defined.lean)
start with a resident workspace and backed, disjoint caller objects.
For all modeled witnesses they produce a `StrictEntry` result, even on
rejection or bank allocation failure. The standalone entry assumes no
scheduled reads. `StrictEntry.unique` fixes the result, workspace fields
and trace for fixed inputs and host behavior. A reached dispatch must
return to its continuation. When a physical call is permitted, its
report must feed the finalizer and epilogue.

The [checked engine](RegScript/CSource/Physical/CheckedEngine.lean)
uses [payload reads and bank peeks](RegScript/CSource/Physical/ReadDefined.lean),
[destination writes](RegScript/CSource/Physical/BankDefined.lean) and
[BATCH cursor moves](RegScript/CSource/Batch/Defined.lean). Each service
eliminates the outer option with a proof for all physical machines,
including rejected operations. [Bank stores](RegScript/CSource/Physical/StoreDefined.lean)
check the length header and both copy ranges. The [release audit](RegScript/CSource/Public/Release.lean)
checks that both entry proofs depend on these services. Separate
[reader proofs](RegScript/CSource/Memory/Defined.lean) require live
input spans, including on short reads.

The [mutation test](check_source_changes.py) reimports a temporary
copy of `rs_peek` and checks its new body directly. An unused read at
`r->bytes.len` fails the initializer check. A returned dereference
of a null literal fails the address check. A cast of a nonzero integer
literal to a pointer fails earlier in the Clang tree reader.

### Which source operations does the checked evaluator cover?

[`Fault.Release.entry`](RegScript/CSource/Fault/Release.lean) applies
to both public functions. **If a checked call returns a value, even
false, it has a complete derivation for the path it took.** A missing
step in an initializer, operand, argument or callee prevents that
return. There are two parts to the proof.

1. **Static coverage.** [Inventory.release](RegScript/CSource/Fault/Inventory.lean)
   compares the ordered tree of compiled operations with a separate
   projection of the imported Clang tree. This covers the 157 recovered
   definitions plus the alternate portable `floor_log2`. It includes
   both arms of branches and the bodies of loops. The comparison omits
   unevaluated `sizeof` operands and constant case selectors. The
   [control check](RegScript/CSource/Fault/ControlCoverage.lean) restricts
   those selectors to integer or enum constants. The [expression
   round trip](RegScript/CSource/Fault/Code.lean) retains the complete
   typed expression, including the operand of `sizeof`.
2. **Execution.** The [statement trace](RegScript/CSource/Fault/ControlTrace.lean)
   replays with the same flow and final state. For every reached
   expression, [Steps.complete](RegScript/CSource/Fault/Evaluate.lean)
   requires successful steps for all strict operands and the operands
   selected by `&&`, `||` and `?:`. [Release.nested](RegScript/CSource/Fault/Release.lean)
   applies the same argument to a nested named call. [Name and
   arity](RegScript/CSource/Fault/Link.lean) uniquely select an internal
   definition for either decoder build, including the two local
   functions called `field`. Other named calls go to the
   [library model](RegScript/CSource/Fault/Library.lean). It implements
   eight functions. Execution in this model stops at `rs_page_instruction`,
   `rs_extension` or `rs_initial_state`. Their bodies fall outside the
   recovered inventory. The return theorem assumes a completed trace.

[Typed accesses](RegScript/CSource/Fault/Primitives.lean) separate
locations from values. An update requires the load, the computation
and the store. [Memory](RegScript/CSource/Fault/Memory.lean) tracks
allocation lifetimes, array identity and the bounds of each subobject.
Each pointer offset checks its intermediate result. Forming a one-past
pointer can succeed. Loading a byte there fails. Subtraction requires
element boundaries in the same array and a representable difference.
Loads require initialized bytes and stores require writable bytes at
the required alignment. Library copies check both ranges and
`memcpy` also requires disjointness. [LP64 integer checks](RegScript/CSource/Fault/Integer.lean)
use the promoted width for arithmetic, including compound updates.
They reject signed overflow, division by zero, invalid shift counts
and `__builtin_clz(0)`.

The [reader proofs](RegScript/CSource/Fault/Readers.lean) instantiate
the evaluator with live reader fields and checked byte storage. They
prove agreement with the resident `rs_peek` and `rs_next` models for
arbitrary live input with a byte remaining, and failure at the end.
The [mutation test](tests/DiscardedRead.lean) also runs the general
evaluator with a small concrete layout. It reimports this edit to
`rs_peek` from a scratch copy of the header.

```c
uint8_t ignored = r->bytes.data[1];
return r->bytes.data[r->pos] | (ignored & 0);
```

The reference satisfies the static check. With position zero, the
same two bytes and a span length of two, the result is unchanged.
At length one the original still returns the first byte and the edit
fails during initialization. [Entry tests](tests/Entries.lean) also
distinguish two early false returns from exhaustion of call depth.

#### What still has to be assumed?

* The checked interpreter follows the imported Clang trees and takes
  one left-to-right operand order. We trust the source extraction,
  preprocessing and Clang types. Other permitted evaluation orders,
  unsequenced side effects, effective types and compiler optimizations
  need separate reasoning.
* [Runtime](RegScript/CSource/Fault/Execute.lean) and the [ABI](RegScript/CSource/Fault/Values.lean)
  take layouts, encodings, enum values, bindings, lifetime management,
  allocation and host callbacks as inputs. They must supply the correct
  subobject boundaries, initialized bytes, fresh identities, disjoint
  representable addresses and valid host effects. The integer model
  chooses two's complement conversions and arithmetic right shift.
  Raw copies conservatively require initialized source bytes, including
  any padding they cover.
* **Coverage is conditional.** Outer `none` can mean a failed check,
  an unsupported operation, an insufficient model of the environment
  or exhausted fuel. The release inventory alone cannot distinguish
  them. The specialized entry theorems prove existence of results in
  their own models. We have no all-input proof that each such result
  has a corresponding successful execution in this interpreter with a
  faithful ABI. In particular, a handler could still compute a wrong
  subscript that its specialized model never evaluates.

### Does changing addresses change the result?

**The modeled verdict and outputs stay the same** if the caller
preserves the witness, host behavior, read schedule, budget and
allocation outcomes. [`pooled_placed` and `standalone_placed`](RegScript/CSource/Public/Placement.lean)
produce a single `Exit` for every permitted placement, including
rejections. The exit includes the optional receipt and pooled balance.
The standalone call has no read schedule.

The caller supplies live, immutable witness spans. Move each allocation
independently, keeping its contents, offsets and aliases. Bytes outside
these allocations may differ. The proof materializes the witness for
the wrapper. It makes no claim about the order of native loads or which
bytes a rejecting call actually reads. The workspace and other writable
objects are separate. They do not share this flat witness memory.

The [workspace results](RegScript/CSource/Public/Relocation.lean)
allow two different comparisons.

* With the same constructor parameters and the same success policy for
  bank allocations, the payload offset and all initial storage bytes
  may differ. Both complete calls agree on the result, error query and
  destruction trace, including constructor or bank allocation failure.
  A physical workspace still has to satisfy the [payload bound](RegScript/CSource/Workspace/Resident.lean).
* The resident slot counts can also differ. `SameSupply` asks whether
  each possible bank request of 1 to 520,000 bytes would fail in both
  runs or succeed in both. This holds when both workspaces can supply
  every request. A bank can then move from resident to separately
  allocated storage. The checked physical reports agree. Changing slot
  counts can change allocation sizes and traces. A new allocation
  failure is observable and can change the verdict.

#### How placement works

A [byte pointer](RegScript/CSource/Memory/Placement.lean) carries its
allocation and offset. A placement assigns a nonzero base to each
allocation. Live byte ranges are disjoint and the end address must fit
in 64 bits. For any such bases, `Represents.exists_image` constructs a
flat byte memory that agrees on all live bytes. `Placement.add` proves
that adding a bounded byte offset gives the exact 64-bit address.

For example, suppose A occupies addresses 100 through 103 and B starts
at 104. The pointer one past A and the pointer to B's first byte both
have address 104. [`Placement.adjacent`](RegScript/CSource/Memory/Placement.lean)
proves the former load faults and the latter reads B. A bounds check
that only asked whether *some* object contained 104 would lose this
distinction.

| Operation | What the proof rules out under its hypotheses |
| --- | --- |
| [Checked byte reads and register writes](RegScript/CSource/Memory/Placement.lean) | Changing bases cannot turn a failed load into a successful one. Numeric snapshot copies agree with allocation-relative `memmove` on every live byte, including overlap. No address outside the destination changes. Register length words have a separate typed model. |
| [Bank operations](RegScript/CSource/Physical/BankRelocation.lean) | Moving between the two supported bank origins preserves captured operands, peeks, pushes and replacements. The proof compares the entire updated arena, including stores from overlapping sources. |
| [Program readers](RegScript/CSource/Walk/Relocation.lean) | Different surrounding bytes cannot change a backed read. A saved offset still restores the correct suffix in another placement. The program length must fit in 32 bits for the offset results. |
| [Decoder match copies](RegScript/CSource/Memory/Match.lean) | For a backed destination and positive distance within initialized history, the additions before the subtraction stay in bounds. Equal initialized prefixes produce equal output even when a match exceeds its distance. |

#### Where pointer values affect control flow

[`Clang.Access.pointer_sites`](RegScript/CSource/Clang/Access.lean)
checks the complete typed expressions for pointer comparisons and
pointer differences in the imported release bodies. It excludes
unevaluated `sizeof` operands. Pointer offsets, assignments and truth
tests such as `if (!p)` are separate from these five sites.

| Function | Result after relocation |
| --- | --- |
| `rs_program_position` | [Subtracting the program base](RegScript/CSource/Walk/Relocation.lean) returns the same exact offset within the same program allocation. |
| `rs_batch_visit` | [The ordering guard](RegScript/CSource/Walk/Comparisons.lean) compares routine starts to the reader origin. Advancing the cursor does not change that origin. |
| `run_deque_program` and `rs_scan_decoded` | [Adjacent descriptors](RegScript/CSource/Walk/Comparisons.lean) have equal body pointers exactly when the positioned scan inputs agree. This uses the parsed directory and live routine ranges. |
| `read_literals` | [The raw or repeated literal null test](RegScript/CSource/Clang/LiteralPointer.lean) follows the payload-fit decision. An empty raw payload at the end can return a nonnull pointer. |

The [mutation test](check_source_changes.py) adds a comparison to
`rs_peek` and requires the inventory check to fail. It also requires
the importer to reject a pointer-to-integer cast. The inventory checks
syntax. Each row has its own execution proof and caller assumptions.

#### What could still slip through?

* **A missed access in a specialized model.** A used read through a
  named pointer can pass the syntax check. A wrong subscript in a
  handler needs a bounds argument for that specific operation. A
  functional proof that drops the read cannot supply it.
* **An invalid intermediate pointer.** Forming an out-of-range pointer
  and moving it back can give a valid final address. The addition
  theorem requires a bound at each application. The checked evaluator
  enforces it on every reached offset. The placement proof still needs
  that premise for each offset in the specialized models.
* **Invalid C objects.** A stale pointer after lifetime end, a bad
  alignment, an effective-type violation, an uninitialized typed load
  or a caller aliasing writable outputs with input can evade a model
  of disjoint live bytes. The placement proof preserves aliases within
  allocations. It does not authorize splitting an array or changing
  the lifetime of a local.
* **Behavior outside the modeled operations.** Signed overflow and
  invalid shifts are checked for reached operations in the restricted
  evaluator. The placement proofs do not establish these checks.
  No global theorem excludes all undefined behavior, assertion failures,
  stack exhaustion, faults inside callbacks, compiler errors or faulty
  hardware. The source proofs do not verify the deployed executable.

The [C11 committee draft](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
describes the abstract machine and storage durations in §§5.1.2.3
and 6.2.4. Automatic storage duration does not prescribe a physical
stack. Sections 6.5.6, 6.5.8 and 6.5.9 distinguish address formation,
subtraction, ordering and equality. These proofs use the restricted
operations above. Replacing automatic objects with calls to `malloc`
would introduce separate allocation, failure and lifetime obligations.

### What does a fresh workspace guarantee?

[`resident_pooled` and `resident_standalone`](RegScript/CSource/Public/Resident.lean)
start with a `size_t` preallocation request. The host creates one
memory workspace. If that succeeds it calls the verifier, reads the
error and destroys the workspace. The [result](RegScript/CSource/Workspace/Lifetime.lean)
separates a host failure from an ordinary script rejection.

| Condition | What the host observes |
| --- | --- |
| More than 1,000 extra cells or a null constructor allocation | No workspace and no verifier call |
| The verifier needs separate storage and the request fails | False verdict, zero counters, zero pooled balance, `RS_WORKSPACE_ALLOCATION` and one free of the workspace |
| All other completed calls | The ordinary result, including rejection, `RS_WORKSPACE_OK` and one free of the workspace |
| Unsupported source operation | No evaluation. The theorems rule this out on the covered paths. |

Only supplied output pointers receive stores. A missing pooled tick
pointer returns early, clears the optional result and resets the
workspace error. There is no separate allocation in that case.

The [Clang reader](RegScript/CSource/Clang/Verifier.lean) parses
[expressions](RegScript/CSource/Clang/Expressions.lean), declarations,
statements and calls. It accepts a program only if projecting it back
reproduces the complete typed tree. [Recovery](RegScript/CSource/Workspace/Recover.lean)
returns all five workspace programs with comments removed. This checks
both directions for these inputs. Review the Clang normalization,
the projection and the meaning assigned to each operation.

The [constructor proof](RegScript/CSource/Workspace/Allocation.lean)
evaluates the arguments of `rs_workspace_create_memory` and binds them
in `rs_workspace_alloc`. The guard precedes allocation. For an admitted
request `n`, the call asks for `sizeof(RsWorkspace) + (15 + n) * 520`
bytes without word wrap. The [payload view](RegScript/CSource/Workspace/Resident.lean)
reads width and slot count back from the initialized fields.
It accepts the release layout with 520-byte cells. The imported
constructor supplies this width, and the [workspace](RegScript/CSourceDeclaredWorkspace.lean)
carries the equality into each reservation. The host
supplies a header size small enough for the maximum allocation and a
payload offset no greater than that size. The contents can be arbitrary.

The [register proofs](RegScript/CSource/Workspace/Registers.lean)
connect these fields to the physical register file. For each register
`r` the address is `520 * r` from the payload base, regardless of
the chosen arena reserve. The imported read and write
operations agree with the file for arbitrary providers. The last
register ends at byte 7,800. An overlapping write may borrow from
the remaining bytes but leaves them unchanged.

The [public driver](RegScript/CSource/Public/Respond.lean) distinguishes
direct returns, failed entry debits and calls to `run_deque_program`.
Direct returns skip finalization. A failed debit reaches the epilogue
without running the body. If a bank allocation fails, Lean executes
the [imported store](RegScript/CSource/Workspace/BankError.lean) of
`RS_WORKSPACE_ALLOCATION`. [Finishing](RegScript/CSource/Workspace/Finish.lean)
then returns false and leaves error code 1 in the live object. The
host queries those same fields before destruction.

For a reused memory workspace, [`execute_pooled` and `execute_standalone`](RegScript/CSource/Public/Resident.lean)
cover both possible previous error states. The [witness prefix](RegScript/CSource/Witness/Guards.lean)
records the error reset even when sizing rejects. The [host](RegScript/CSource/Public/Presentation.lean)
can also fail authentication before making the call. In that case it
publishes zero counters and leaves the previous diagnostic alone.

The [cleanup model](RegScript/CSource/Workspace/Cleanup.lean) lets the
optional backend set the workspace error. The [finish proof](RegScript/CSource/Workspace/Finish.lean)
checks that the verifier reads this status after the callback.
[Mutation tests](check_source_changes.py) regenerate C
after storing the width as the slot count, inverting the final success
test and reporting success on a null bank allocation. The constructor,
cleanup and error-store proofs must each detect their own change.
The [C allocation test](../interpreter/bank_allocation_test.c)
intercepts `malloc`, `calloc` and `free` in the verifier. It checks
exact capacity, reuse after failure and the pointer freed after both
success and rejection. One case uses two cursors and a two-byte array.
A batch advances cursor 1 and then sets its age to one. A standalone
`RESTORE` call subtracts one from that age. Clearing the ages at
either call boundary would make the program fail. The allocation is
exactly two bytes. The test also checks that 255 cursors fit beside a
520-byte bank and that an implicit queue inherits no cursor bindings
when reusing the workspace.

The host supplies valid objects, distinct storage for successful
allocations and the allocator replies. The workspace trace includes
the final release of the workspace. The [bank cleanup proof](RegScript/CSource/Batch/Release.lean)
checks the argument to `free` separately within each call. It models
a workspace block and a separate block local to that invocation.
It does not trace every store or allocator effect through one shared
C heap. Extension layout and external backend behavior remain outside
the memory workspace result.

### How does the verifier determine an input allowance?

[`Reserve.run_eq`](RegScript/CSource/Reserve/Entry.lean) interprets
[the imported function](RegScript/CSourceReserve.lean) for an arbitrary
list of backed records. It covers both stores on success. Rejection
occurs before either store. [`early`](RegScript/CSource/Reserve/Entry.lean)
also covers null arguments, including a missing array for a nonzero
count. The caller owns separate writable outputs and supplies one
record per counted element whenever the array is read.

The [record proof](RegScript/CSource/Reserve/Resolve.lean) checks the
physical and decoded sizes and the expansion limit, then relates the
header result to the wire rules. No explicit amount can equal the C
sentinel `UINT32_MAX`. The [loop](RegScript/CSource/Reserve/Scan.lean)
keeps checking records after it stops adding. The [settlement proof](RegScript/CSource/Reserve/Settlement.lean)
resets the total if no input participates and proves that the debit and
tick conversion fit. The [standalone call](RegScript/CSource/Reserve/Single.lean)
uses this same interpretation for its one stack record.

Reservation and [directory scanning](RegScript/CSourceReleaseDirectory.lean)
both use the [imported header program](RegScript/CSource/Directory/Header.lean).
[`DequeHeader.read_eq`](RegScript/CSource/Directory/Reader.lean) covers
all input bytes, including the exact suffix left after a successful
read. Both callers discard partial stores and cursor updates on
failure. The final `pos < len` test uses the reader position after
the optional contribution. A header that ends exactly at the span
limit fails.

[`bind_eq`](RegScript/CSource/Directory/Reader.lean) also permits a
nonzero starting offset. After a successful read the next operation
receives a live reader into the same span. [`word_bind`](RegScript/CSource/Memory/Input.lean)
and the [field lemmas](RegScript/CSource/Memory/Fields.lean) connect
that reader to the independent parser by comparing the unread bytes.
A failed read skips the continuation. This lets the directory use the
physical cursor throughout while the specification consumes a list.

### How does the directory determine the storage request?

The [wrapper plan](RegScript/CSource/Directory/Plan.lean), [bank
layout](RegScript/CSource/Directory/Banks.lean) and [routine
directory](RegScript/CSource/Directory/Routines.lean) come from looking
up `run_deque_program`, `deque_layout` and `rs_directory_ranges` in the
same table. Each `round_trip` ties the selected plan to the generated
function. With 64 bank slots, `decode_layout` recovers arbitrary initial
byte counts, width ranges and length prefixes and both choices of initial
occupancy. [`fields`](RegScript/CSource/Directory/Placement.lean) checks
the actual release values.

[The wrapper](RegScript/CSource/Directory/Start.lean) binds both
directory calls to the same reader, initially at zero. It passes the bank state to `deque_layout` and
the local descriptor array to `rs_directory_ranges`. Only after both
succeed does it take all remaining bytes as the main program.

The [cursor storage proof](RegScript/CSource/Directory/CursorStorage.lean)
shows that four bytes per declared age fit in the workspace’s 255-entry
`uint32_t` array.
It checks the zero fill, the independent 520,000-byte bank limit and
the entry charge of one tick per region and routine descriptor.

[The imported bank loop](RegScript/CSource/Directory/Banks.lean)
reads the capacity and width code, removes the array flag, and checks
capacity against the space remaining divided by the slot stride.
[`banks_bind` and `place_eq`](RegScript/CSource/Directory/BankTable.lean)
preserve the input span and prove the guard equivalent to the
specification's product bound. Variable-width slots
include a two-byte length. [`descriptor`](RegScript/CSource/Directory/Placement.lean)
shows that the packed representation recovers the width, array flag
and initial count. Arrays start full, so the allocator must supply
zeros even when the resident cells have room.

### How does an alias reuse a scan?

[The first loop](RegScript/CSource/Directory/Routines.lean) reads the
packed length and arity, followed by the optional result count or mask.
[`descriptor_bind`](RegScript/CSource/Directory/Descriptor.lean) compares
these reads with the wire parser. [`sizes_bind`](RegScript/CSource/Directory/Lengths.lean)
connects the position after the last descriptor to the start of the
body area. A zero length in position zero fails immediately.

For loops starting at zero, `decode_definitions` recovers the alias
distance from the subtraction for every decimal operand. The separate
`lookback_eq` lemma establishes that this distance is one in the release.
For a zero at position `i`, [`alias_safe`](RegScript/CSource/Directory/Lengths.lean)
proves that the subtraction in `defs[i - 1]` cannot wrap and the index
lies in the completed prefix. This holds even when a later scan fails.

The second loop copies only the previous body span for a zero length.
The [scan loop](RegScript/CSource/Directory/Start.lean) reuses its two
depth maxima. Each alias keeps its own arity and return mask.
[`alias_previous` and `definitions_eq`](RegScript/CSource/Directory/Definitions.lean)
compare the spans, deterministic body summaries and unread suffix with
a scan of every entry. [`programPreflight_eq`](RegScript/CSource/Directory/Preflight.lean)
compares the directory reader and ordered scan with the executable
model, using each resolved body start to check nested call order.
The reader and descriptor arrays must be backed and disjoint.

### Why can a batch safely replay its payload?

The [directory](RegScript/CSourceReleaseDirectory.lean) fixes the arity
and return mask of each routine ID, including aliases. It also fixes
each cursor’s region. The [count proof](RegScript/CSource/Batch/Peak.lean)
checks that at most 255 cursors span all regions. The interpreter
initializes their ages once, outside the memory arena, at no tick cost.

A `BATCH` contains one or more records followed by `ff`. The first
byte of each record selects a directory entry. Each argument begins
with two canonical uint32 fields. A literal then consumes exactly
its declared length, including any `ff` bytes. The scan checks cursor
IDs without consulting live ages. The [progress proof](RegScript/ReleaseBatch/Progress.lean)
bounds the number of records by the payload length, even at arity zero.

The [call checks](RegScript/ReleaseCalls.lean) compare stored body
offsets. A complete self-call or forward call in a routine ends the
scan successfully. Every record reached during ordinary execution in
a routine therefore enters a lower body. Calls inherit the enclosing
ordinal and branch depth. Only a standalone call in main can request
`RESTORE`. The caller saves registers before loading arguments.
On return, the invoked ID’s mask selects the registers to keep from
the callee. The rest of the machine state comes from the callee.

The [register shadow proof](RegScript/ReleaseShadow.lean) models the
two register arrays, the complement of the return mask and the dirty
bits. It starts with arbitrary scratch contents. Each write preserves
the callee’s view and leaves the base registers equal to the result of
applying `RESTORE` at that point. The proof works at the value level.
The backing pointers and the ordering of stores in C still require
separate justification.

In the [executable specification](RegScript/ReleaseBatch.lean),
`replay_eq` compares streaming the same bytes with executing the
decoded calls. The comparison includes failures and any unread
suffix. Both paths use the same services for moving a cursor, reading
a bank, debiting work, writing a register and calling a routine. Each
record receives the state left by its predecessor.

The [decoder](RegScript/CSource/Batch/Decode.lean) checks the typed
trees for the call driver, record and argument functions, shared
cursor helper, directory layout and program entry. This result does
not establish that the C pointers implement the abstract services.
The [preflight](RegScript/CSource/Batch/Preflight.lean) returns the
directory cursor count. The [capacity proof](RegScript/CSource/Batch/Capacity.lean)
relates the scanned batch to those same bindings. The [arity proof](RegScript/DirectoryArity.lean)
bounds both signature forms by the fifteen argument registers.
The [transfer proof](RegScript/CSource/Batch/Transfer.lean) follows
a borrowed bank value through the age update, debit and register copy.
The [shared storage proof](RegScript/CSource/Batch/Shared.lean)
compares the final memory and unread suffix. Callees may have changed
both the banks and the cursor words. The [register projection](RegScript/CSource/Physical/Registers.lean)
uses the return mask to select the result and saved register cells.

### What happens at a frame boundary?

The [initializer and driver](RegScript/CSource/Walk/Driver.lean)
recover the stores in `start_walk`, the loop comparison in `walk`
and the returned status. The inverse proofs cover both bit literals
in each integer store and every supported comparison and return.
The [step decoder](RegScript/CSource/Walk/Step.lean) checks the
[tests](RegScript/CSource/Walk/Tests.lean) and
[actions](RegScript/CSource/Walk/Actions.lean) separately, including
the addresses passed to helpers. All three readers must reproduce
the complete typed tree from the values they recover.

The order of statements survives emission, but some grouping is
lost. With three actions `a`, `b` and `c`, both `seq (seq a b) c` and
`seq a (seq b c)` generate the same three statements in one block. The reader
[groups them to the right](RegScript/CSource/Walk/Sequencing.lean)
within each block. [`step_iff`](RegScript/CSource/Walk/Inverse.lean)
proves that it recovers this form exactly when the input is the
program's emitted tree. A bare conditional action stays distinct
from a conditional block, even when the block has one statement.

Why is that enough? The evaluator passes the rest of the computation
to each statement. In both groupings, `a` receives the continuation
that runs `b` followed by `c`. A return or a missing helper result
skips the continuation in both. [`run_recovered`](RegScript/CSource/Walk/Evaluation.lean)
proves equal results for every step program, state, mode and choice
of helpers. This is a theorem about the step language and its typed
tree. Whether an arbitrary step program yields well-scoped C is a
separate question.

[`Step.call_eq`](RegScript/CSource/Walk/Evaluation.lean) applies this
proof to the [imported `rs_walk_step` selected by name](RegScript/CSource/Walk/Code.lean).
It compares the result with evaluating the release code supplied to
the generator, including helper effects and missing results.

The walker looks up three more programs by name to enter and
revisit frames. Follow a repeat whose last ordinal is 2.

1. [`enter_repeat`](RegScript/CSource/Frame/RepeatIR.lean) stores the
   parent limit, resume offset, outer ordinal, body length and visit
   count. A scan visits the body once and leaves the ordinal slot
   alone. Execution sets the count to 3, zeroes the slot and machine
   ordinal and marks the machine as inside a loop. The [caller](RegScript/CSource/Frame/Repeat.lean)
   proves that even a last ordinal of 255 gives 256 visits.
2. [`next_repeat`](RegScript/CSource/Walk/Repeat/IR.lean) decrements
   the count **before** testing it. On the first two returns the
   count drops to 2 and then 1. Each time the helper increments
   the slot, copies the new ordinal to the machine and rewinds
   the reader. It reads the old slot value and needs no previous
   value for the machine ordinal or reader position.
3. At zero remaining visits the helper returns false after writing
   just the count. This is also the first return during a scan. The
   proof only requires a live count whose initial value is 1, so
   leaving the scan's ordinal slot uninitialized is safe.

The [slot proof](RegScript/CSource/Walk/RepeatSlots.lean) projects the
writes back into the arrays and proves preservation of inactive slots.
The [memory model](RegScript/CSource/Walk/Repeat/Memory.lean) requires
distinct addresses for the fields. The caller supplies live storage.

The [`enter_branch` interpreter](RegScript/CSource/Frame/BranchIR.lean)
separates the bounds checks, the call to `rs_source` and the frame
stores. Both arm lengths must fit, even when execution
will skip one arm. [The scanner](RegScript/CSourceScanControl.lean)
proves that CompactSize produces a 64-bit length. `bounds_eq` proves
that the two unsigned subtractions preserve the available space.
The first guard bounds the split before its 32-bit cast. This rejects
oversized lengths up to `2^64 − 1` while accepting an arm ending
exactly at the reader limit.

A scan starts in the true arm without reading the condition. During
execution the empty byte string means false, the single byte
`01` means true, and every other value fails. The [proof for both
64-bit ABIs](RegScript/CSource/Frame/BranchProof.lean) checks the
condition, the saved parent limit and resume offset, and the next
reader position and limit.

These are specialized interpreters for the recovered typed programs.
Review the assignment of C fields to model cells, the separation of
the branch helper into stages and the contract of `rs_source`.
The proofs assume 64-bit `size_t` and the declared structure layouts.

[`Walk.Returned`](RegScript/CSource/Walk/Main.lean) requires a
machine state at the end of the loop, even on `INVALID`. A missing
helper result cannot supply one. For a main span of at most 4,000,000
bytes, [`preflight_trace`](RegScript/CSource/Batch/Preflight.lean) proves the
scan returns a status and the directory cursor count, even if no
batch uses those cursors. [`mainWalk`](RegScript/CSource/ExecRange/Invocation.lean)
then accounts for every step of execution under the successful scan
premise. Its [`OnFrame` condition](RegScript/CSource/ExecRange/Header.lean)
requires the reader to agree on live windows where the scanner can
decode the next instruction. This lets the ordinary reader and the
reader with the actual cursor bound share the branch and repeat proofs.

The [header decoder](RegScript/CSource/Header/Program.lean) selects
`walk_header` by name. For any input tree, `read_iff` says the kernel
parser recovers that entry exactly when the input equals the Clang
import. The [header projection](RegScript/CSource/Header/Arms.lean)
reads the debit and REPEAT branch from `walk_header`, the family
tests from `packed_instruction`, IF from `packed_control` and
policy dispatch from `packed_policy`. `round_trip` checks the projected generator and `imported`
checks the production source. `selected_ok` joins the two checks to
the name lookup.

The projections check fixed statement shapes and extract operands,
tests and results. The interpretation of those shapes still needs
review. The release proofs compare the resulting
[operand reads](RegScript/CSourceReleaseHeader.lean) and
[execution](RegScript/CSource/ExecRange/Dispatch.lean) to the independent
frame and replay models.

On a header, the [dispatch projection](RegScript/CSource/Header/Dispatch.lean)
recovers the shift, mask, bank interval and debit amount from Clang.
`split_eq` checks the family and destination for all 256 byte values.
The [marker decoder](RegScript/CSource/Header/Operands.lean) recovers
the family test.
`marker_eq` checks the imported test even for arguments supplied
independently of the header byte. The [primary test](RegScript/CSource/Header/Arms.lean)
returns first for `TRIM`, `LOADPATH`, `SHA256STREAM` and `JOIN`.
`immediate_marker` checks all 256 bytes. Family 15 reaches this
marker immediately. Family 8 consumes both ALU fields before deciding
whether to signal SUCCESS. The `0xcf` byte selects `LOADPATH`.
The [policy projection](RegScript/CSource/Header/Predicates.lean) checks
the priority of `PATH TAPBRANCH` over reserved selectors.
The parser checks that scan
mode skips the charge and a failed debit exits before the increment.
`paid_eq` gives the execution result for any debit and dispatch
services. [Ordinary instructions](RegScript/CSource/ExecRange/Dispatch.lean)
and [batch calls](RegScript/CSource/Batch/Walk.lean) share this operation.

[`ordinary_bytes`](RegScript/ReleaseControl/Admission.lean) identifies
the operand span in the actual input. If the reader saw `args ++ rest`
after the header, subtracting the unread length gives exactly
`args.length`. [Execution](RegScript/CSource/ExecRange/Dispatch.lean)
takes that prefix of the original bytes and uses the header it read.
A special frame can carry only a bank operation, batch or routine call.
`no_special_ordinary` rules out a second source of ordinary headers.

After admission, [`ordinary`](RegScript/CSource/Header/Execution.lean)
uses the imported family comparison to choose a handler. On the base
arm it passes the two unsigned arguments in their recovered order.
On the policy arm [`sourcePolicy`](RegScript/ReleasePolicy.lean) reads
the kind and `policyCall` routes it to `rs_policy_op`.
For example, the prefix `b5 04` selects `P_ADD` (kind 4) and
destination 5. Swapping the arguments would select `P_SUB` (kind 5)
and destination 4.
The two routing proofs allow arbitrary handler results.
[`sourceExecute_route`](RegScript/ReleaseOrdinary.lean) applies the
proof to the release machine. The physical action uses the same
[recovered calls](RegScript/CSource/Physical/Ordinary.lean).

For a base instruction, [`execute`](RegScript/CSource/Header/BaseSelection.lean)
looks up `scan_base` and `skip_vector` by name. Each lookup agrees
with parsing a tree exactly when the tree is the one projected
by the generator. The proof computes both typed bodies once and
the kernel checks each proposal. A missing declaration or a failed
decode gives no execution. A truncated operand returns `INVALID`.

The [base switch](RegScript/CSource/Header/BaseSwitch.lean) reads the
fixed widths from Clang's positional initializer. The first element
of `ArrayFiller` is the default for omitted entries. It occupies no
opcode slot. The decoder preserves interior zeros and fills the
remaining slots through index 15. `table_bound` proves the high
nibble indexes this table. The packed walker uses the base scanner for
READ and the long PATH and CHAIN forms. The short forms have their own
[length checks](sail/WalkHashSkip.lean). [`vector_order`](RegScript/CSourceScanBase.lean)
checks that the [three calls](RegScript/CSource/Header/BaseRead.lean)
skip the prefix, read the count and skip that many bytes. The physical
reader proof covers all suffixes, including truncated operands.

The [ordinary handlers](RegScript/CSource/Header/Ordinary.lean)
pass through the scanner’s result. The base scanner returns only
`COMPLETE` or `INVALID`. The policy scanner can also return a success
marker. The [result proofs](RegScript/CSource/Header/Results.lean)
relate these returns to the physical readers. Clang also supplies
the [marker comparisons](RegScript/CSource/Header/Predicates.lean).
For every kind that reaches the ordinary policy reader,
[`native_policy_eq`](RegScript/CSourceReleaseFrame.lean) shows that the
reference destination restriction is inactive.

A [direct call](RegScript/CSource/Header/Invoke.lean) reads a
one-byte routine ID and the arguments required by that directory
entry. The headers `5c` and `5e` select `CLOBBER` and `RESTORE`.
Only main can use `RESTORE`. A [batch](RegScript/CSource/Header/Batch.lean)
contains one or more `CLOBBER` records and ends with `ff`. Each
record inherits the enclosing ordinals and branch depth.

The [call checks](#why-can-a-batch-safely-replay-its-payload) compare
resolved body positions, including those of aliases. A complete call
to the same or a later body in a routine produces a success marker
during scanning. The [completion proofs](RegScript/CSource/Header/Completion.lean)
track both return tags. Execution resumes only after the helper
returns a completed state.

A [bank instruction](RegScript/CSource/Header/Bank.lean) requires a
register destination, so the four-bit destination cannot be 15.
The [operand decoder](RegScript/CSource/Header/BankRead.lean)
distinguishes the short and explicit bank IDs. The [field reader](RegScript/CSource/Bank/ScanFields.lean)
uses the resolved ID to check the cursor binding. Age mode `f8`
reads two ULEB32 values for the selector and argument. Mode `ff`
reads a ULEB32 distance, and `f0` through `f7` read one upper byte.
The [scanner](RegScript/CSourceBankScan.lean) rejects a truncated
operand. `HeaderCompletion.scan_eq` connects these reads to the
header’s return expression.

The [control arm](RegScript/CSource/Header/Control.lean) identifies
the depth guards, reader arguments, charge operand and frame slots.
The [repeat initializer](RegScript/CSource/Frame/Repeat.lean) supplies
one visit for a scan. Execution saves the outer ordinal and initializes
the new ordinal to zero. Widening before addition permits 256 visits.
The [IF initializer](RegScript/CSource/Frame/Branch.lean) checks each
arm against the remaining window before narrowing its end. Its decoder
accepts the two supported Clang representations of `size_t` promotion.
Scanning enters the first arm without reading the condition. Packed
execution requires eight bytes for register and bank conditions. Zero
vectors select the false arm. For other valid operands, any nonzero
byte selects the true arm. The [mounted circuit](RegScript/Nano/Control/ConditionFrame.lean)
copies the selector from instruction byte one and tests the live bytes
using the [same rule](RegScript/Nano/Values/ValueTest.lean).
C checks depth before reading operands. The [scanner model](RegScript/CSourceScanEngine.lean)
can inspect immutable operands first. [`checkedStep_eq`](RegScript/CSource/Frame/Admission.lean)
proves that checking depth as soon as the `50` or `53` prefix
is visible gives the same walk step, even with malformed lengths.
The comparison omits the discarded cursor on rejection. The actual
read traces can differ.

Routine calls have a different stopping rule. The [two routine
lookups](RegScript/CSource/Walk/RoutineCode.lean) select
`scan_deque_routine` and `call_deque_routine` by name and recover
the same plans as the separate Clang imports. The [scanner](RegScript/CSource/Walk/Scan.lean)
records the largest loop count and the largest difference between
total depth and loop count. The two maxima can occur at different
instructions. [`guard_iff`](RegScript/CSource/Walk/Depth.lean)
shows that adding the caller's live counts to the respective maxima
fits both limits exactly when every visit fits. The [call proof](RegScript/CSource/ExecRange/Declared.lean)
derives the bounds on those maxima from the successful scan and
checks the unsigned 32-bit calculation. The [routine loop](RegScript/CSource/Walk/Invoke.lean)
can succeed only after the reader reaches its limit and the local stack
returns to the saved caller depth. [`scanSource_eq`](RegScript/CSourceDeclaredPreflight.lean)
and `callSource_eq` prove the existence of defined results before
the caller projects them to acceptance or rejection.

### Where does the signing position come from?

[Directory spans](RegScript/Nano/Directory/Spans.lean) give each
stored body its starting offset. An alias reuses the preceding span.
[Execution](RegScript/ReleaseControl.lean) adds the current body’s
start to each local opcode offset. A repeat visits the same offsets
on every iteration. [CheckNanoSites](CheckNanoSites.lean) compares the
directory spans with the offsets seen while executing calls and a repeat.

The [operand rule](RegScript/Base.lean) strips the position bit before
resolving a literal or reading a one-byte register. The register supplies
only the hash type. The [source handler](RegScript/Verifier/Source/Value.lean)
uses the address of the header two bytes before the reader cursor when
the bit is set and the unset value otherwise. The [cache](RegScript/CSource/Value/Cache.lean)
keeps all seven rows when the position changes and clears their validity
mask. Each miss fills only the requested row.

### What does a segment read consume?

Suppose bank zero contains four values, the oldest nine bytes long.
The four bytes `03 10 82 40` give [`rs_segments`](../interpreter/memory.c)
three selectors. With enough budget, it returns five spans and consumes
four ticks.

| Byte | Effect | Spans added | Ticks |
| --- | --- | ---: | ---: |
| `03` | Read the selector count and pay for three selectors | 0 | 1 |
| `10` | Borrow the one-byte constant zero | 1 | 0 |
| `82` | Pop the newest three values, returning them in their original order | 3 | 0 |
| `40` | Read the remaining nine-byte value at age zero | 1 | 2 |
| End of loop | Pay for five output spans | 0 | 1 |

The [accounting theorem](RegScript/CSource/Memory/Consumption.lean)
proves this rule for every successful read. After the count byte the
reader consumes exactly that many selectors, leaving the suffix intact.
The two fixed charges round the input count and the expanded span count
up to units of eight. Each individual bank read separately rounds its
payload length up to units of eight bytes. A plural pop has no such
payload debit. `physical_consumption` proves the same result for the
[physical bank and meter](RegScript/CSource/Physical/Segments.lean). The theorem
does not assign a total cost to failed attempts.

Why is `*used == 64` enough to guard the next scalar write? The loop
starts at zero. Each scalar adds one after checking for equality. A
group adds between one and 64 and checks the sum before writing. The
[prefix proof](RegScript/CSource/Memory/Bounds.lean) therefore bounds
every reachable loop head, including the one before a failed read.
Even a rejected group tests a sum of at most 128. For an admitted
group, iteration `j` reads old position `count - k + j` and writes
`parts[used + j]`. The proof checks the 32-bit arithmetic and the
[physical slot](RegScript/CSource/Bank/Span.lean) under the bank layout
invariant. [Capture](RegScript/BankBorrows.lean) keeps the old bytes
available after the count drops.

### Where do the memory operations come from?

The [memory imports](RegScript/CSourceMemoryLayout.lean) recover the
two [segment functions](RegScript/CSource/Memory/Segments.lean) together.
The append guards, loop bound, and both charging sites must agree.
[Execution](RegScript/CSourceReleaseSegments.lean) uses the recovered
program, the byte reader and [selector dispatch](RegScript/CSourceMemoryServices.lean).

* The [cursor reader](RegScript/CSource/Memory/Cursor.lean) recovers
  the exact statement order for any list of operations of each kind.
  For [`rs_byte` and `rs_take`](RegScript/CSourceReaderCore.lean),
  the [two program proofs](RegScript/CSource/Memory/CursorProof.lean)
  compare execution of the parsed Clang statements with these operations.
  `Reader.Live` requires `pos ≤ len`, a representable length and live
  backing bytes. A null base requires an empty span. At end of input,
  `rs_byte` leaves the cursor and output alone. A successful `rs_take`
  borrows the prefix at the old position when an output is requested.
  The [decoder's `take`](RegScript/ZstdPrimitives.lean) saves the old
  pointer, advances it and subtracts the count. [`call_take`](RegScript/RVZstd.lean)
  covers this helper in the linked RV64 image.
* The [header](RegScript/Header.lean) executes the recovered [ULEB32
  loop](RegScript/CSource/Memory/Uleb.lean). The [policy scanner](#how-does-the-policy-scanner-know-where-to-resume)
  runs the recovered [CompactSize reader](RegScript/CSource/Memory/Compact.lean)
  and [literal guard](RegScript/CSource/Memory/Literal.lean). Both
  integer inverses check the entire tree on every successful import.
  Their round trips cover the release programs, including all three
  admitted CompactSize ABI variants. The literal inverse covers every
  expression in its grammar. One cast convention must fit the whole
  expression. In [`skip_literal`](RegScript/CSource/Memory/LiteralIR.lean)
  the comparison precedes narrowing to `size_t`. On a 32-bit target
  a request for 2³² bytes would narrow to zero. The guard rejects it
  before the cast and leaves the cursor unchanged.
* [Selector rules](RegScript/CSource/Memory/Source.lean) include the
  constant array, zero buffer extent and ordinal guard. Lean checks all
  256 bytes inside and outside a loop. It proves the constant spans fit
  their arrays before projecting their contents. The [operand reader](RegScript/CSource/Memory/Operand.lean)
  requires a successful byte read before resolving that same selector.
* [Destination routing](RegScript/CSource/Memory/Write.lean) reads the
  bank and overwrite flag directly from `rs_write_value`. The inverse
  covers all 64 bank indices and both values of the flag.
  The [cell reader](RegScript/CSource/Memory/Cells.lean) checks the
  register address and the fetch and store comparisons. Its inverse
  covers arbitrary lists of write steps. The [transfer proof](RegScript/CSourceWrite.lean)
  tracks overlap and the provider state returned on failure.
* [Site selection](RegScript/CSource/Memory/Site.lean) recovers an ordered
  list of stores. The [cache proof](RegScript/CSource/Value/Cache.lean) checks
  that a repeated site retains its flags and a changed site clears them.
* Policy kinds `0x16` and `0x17` select slices of program bytes.
  The [reserved kinds](RegScript/CSource/Header/Stack.lean) `0x18`
  through `0x1a` terminate the main scan successfully and invalidate
  a routine definition. Replay cannot dispatch them as ordinary
  instructions. [Nano](RegScript/Nano/Program/DataProgram.lean) checks
  the same exclusion on the instruction tape.

The inverse theorems compare complete normalized Clang trees in the
supported grammar. The interpretation of fixed statement patterns,
the Clang import, pointer validity and provider contracts still need
review. These results cover declared execution. They do not certify
the general C abstract machine or the compiled instructions.

### How does a bank write reach a byte range?

Consider a bank with four slots, three live values and its oldest value
in slot 3. The live slots in order are 3, 0, 1. A `BWRITE` at age 1
selects the middle value. Its forward position is `3 - 1 - 1 = 1`.
Adding that to the oldest slot gives 4, which wraps to slot 0. The
destination therefore begins at the bank's base address. At age 3,
C rejects before reading the source register or charging for the copy.

For `PUSHFRONT`, bit 6 of the extended PUSH label selects the front
and bit 7 remains part of the bank ID. For example, `0x41` selects
bank 1 and `0xc1` selects 129, outside the 64-bank limit. The
[mounted store](RegScript/Nano/Bank/Front.lean) indexes rows by age.
A successful prepend writes the old live count as the new oldest
age and increments the count. All previous ages retain their values.
The [instruction proof](RegScript/Nano/Mounted/BankPush.lean) covers
unavailable banks, full banks, width checks and the copy debit.

Lean imports all eleven deque functions in [memory.c](../interpreter/memory.c).
[BankSource](RegScript/BankSource.lean) checks
the two instruction functions and the shared descriptors in both
translation units. [BankStorageSource](RegScript/BankStorageSource.lean)
and [the slot import](RegScript/CSourceBankStorage.lean) cover storage,
with [the index import](RegScript/Deque.lean) for wraparound.
[Memory layout](RegScript/CSourceMemoryLayout.lean) covers register
selectors and the charge for a bank read.

1. The [instruction reader](RegScript/CSource/Bank/Decode.lean)
   recovers the enum order, age boundaries, ID mask, charges and count
   shifts. [Execution](RegScript/CSourceDeclaredBankOps.lean) uses
   the [recovered program](RegScript/CSource/Bank/Program.lean).
   [`same_operands`](RegScript/CSource/Bank/Framing.lean) checks the
   bank ID, optional age and unread suffix against the scanner for
   every admitted kind and four-bit destination, including truncated
   input. [Dispatch](RegScript/CSource/ExecRange/Dispatch.lean)
   takes the destination from the header and the kind from the next
   byte. The execution decoder uses the 32-bit opcode calculation
   and supplies the bank ID and age to the machine. For example,
   after `b3`, both `44 02` and `a0 04 02` read bank 4 at age 2
   into register 3. Only the second form consumes an explicit ID.
   A failed machine check can stop execution before the last
   operand is read. [`word_age`](RegScript/CSource/Bank/Age.lean)
   proves that the 32-bit arithmetic on a byte ordinal and the
   64-bit register read agree with the interpreter, including failure
   on a reverse index smaller than the ordinal.
2. [`write_guard`](RegScript/CSource/Bank/Write.lean) proves the
   early rejection has the same result as the release evaluator's
   later test. Indexed ages preserve the state. A cursor move can
   change an age, but `resolve_banks` proves it preserves the banks.
   The late debit on an invalid age affects only discarded state.
   The live-age test licenses the cast to `uint32_t` and both
   subtractions. This proof
   compares results, leaving the cost of failed attempts outside it.
3. [`index_iff` and `slot_iff`](RegScript/CSource/Bank/Address.lean)
   cover every expression in the two typed tree languages.
   [`write_span`](RegScript/CSource/Bank/Span.lean) proves the stride
   product fits in 32 bits and the entire destination slot stays inside
   the bank. It assumes a positive stride, valid first slot, count at
   most capacity and an admitted layout inside the 520,000-byte arena.
4. The [slot codec](RegScript/CSource/Bank/Codec.lean) reads the two
   length offsets, shift and payload displacement from the writer.
   The reader must agree with all four and use the same `size_t` width.
   The [ring reader](RegScript/CSource/Bank/Ring.lean) requires the
   same advance on full overwrite and front removal. For a bank operand
   the [selector reader](RegScript/CSource/Bank/Read.lean) also recovers
   which ordinal to use and how much to debit after a successful peek.

Each reader checks the [entire typed tree](RegScript/CSource/Clang/Equality.lean)
against the reconstructed program. [Literal reads](RegScript/CSource/Clang/Integer.lean)
check the decimal value and C type. This catches a change in a fixed
statement even when it supplies no variable operand. Review the
handwritten meaning of those fixed patterns, especially if changing
both the printer and the expected tree. The proofs depend on the Clang
import, valid backing storage and the [borrow and copy model](RegScript/BankMemmove.lean).
They do not establish general C pointer semantics or certify native
instructions for these functions.

### Does a slot fit in the allocation this program actually requested?

The [allocation test](../interpreter/bank_allocation_test.c) requests
two bytes for two one-byte slots. Its two 32-bit cursor ages occupy
separate workspace. An access at offset two would be below the
520,000-byte limit and already outside this allocation.

The [physical entry](RegScript/CSource/Physical/Body.lean) takes the
actual reservation returned after preflight. Every [machine state](RegScript/CSource/Physical/Effects.lean)
has the same starting budget, reservation and bank extent throughout
a run. [`fresh_fits`](RegScript/CSource/Bank/Extent.lean) establishes
the extent from the parsed directory. A bank operation has to preserve
it before execution can continue, including inside a routine or batch.

* [`slot_backed`](RegScript/CSource/Bank/Backing.lean) relates the
  imported index and 32-bit product to the descriptor. [`slot_eq`](RegScript/CSource/Physical/Slot.lean)
  checks the two byte loads and unsigned length calculation for a
  variable slot. Fixed slots omit the header. The [shared memory](RegScript/CSource/Physical/Arena.lean)
  starts the bank arena at the reservation base. For the implicit
  queue, [`defaultView`](RegScript/CSourceDeclaredWorkspace.lean)
  interleaves two length digits per slot with the payload for these
  proofs. The allocation holds only the 520,000 payload bytes. The
  separate 1,000 length words account for the other 2,000 view bytes.
* [Peek and pop](RegScript/CSource/Physical/Read.lean) read the selected
  span. [Group capture](RegScript/CSource/Physical/Capture.lean) saves
  addresses and lengths in forward order. [`group_view`](RegScript/CSource/Physical/Segments.lean)
  checks the bytes of all those spans after shortening the bank.
* [Push and replacement](RegScript/CSource/Physical/Publish.lean) use
  the [header stores and payload copy](RegScript/CSource/Physical/Store.lean).
  [`store_shared`](RegScript/CSource/Physical/Footprint.lean) compares
  every byte of the register and bank view. [`memory_stable`](RegScript/CSource/Physical/Shared.lean)
  proves that changing the separate cursor storage leaves this view
  unchanged.

### Can the C code use an input pointer directly?

The [reservation](RegScript/CSource/Batch/Memory.lean) places the
banks in block zero at byte 7,800, after the fifteen registers, or
at byte zero in a separate allocation in block one. The
[register model](RegScript/CSource/Physical/Registers.lean) uses
block two for temporary inputs. The [cursor words](RegScript/CSource/Directory/Bounds.lean)
occupy block three.

* [`WRITE`, `PUSH` and `BWRITE`](RegScript/CSource/Physical/ToBank.lean)
  take the [pointer and length](RegScript/CSource/Physical/Input.lean)
  from `read_cell`. The machine charges for that length before changing
  the bank. A variable slot stores the length **before** `memmove`.
  [`store_register`](RegScript/CSource/Physical/Borrow.lean) uses the
  reservation to show neither header byte can overwrite the source.
* [`READ`, `POP` and `POPFRONT`](RegScript/CSource/Physical/FromBank.lean)
  save a pointer and length. For a pop, the [read proof](RegScript/CSource/Physical/Read.lean)
  checks the span in the arena **after** removing the entry. Once the
  debit succeeds, [`receive`](RegScript/CSource/Physical/Receive.lean)
  calls the imported cell writer with that span.
* A computed result uses the same cell writer with a temporary input.
  [`write_shared`](RegScript/CSource/Physical/Borrow.lean) shows that
  assigning a register before or after assembling the memory gives the
  same bytes, capacities and length fields.

### Can MOVE copy from the same bank it pushes to?

Yes. For example, unary unframed JOIN with selector `0x40` and destination 15
reads the newest value in bank zero and pushes a copy onto that same
bank. This form pays dispatch only. A full bank rejects the
push because this instruction cannot overwrite.

The [selector](RegScript/CSource/Physical/Source.lean) captures the
pointer and length. Named registers and live bank slots use
[borrowed inputs](RegScript/CSource/Physical/Value.lean). The
[bank read](RegScript/DequePrograms.lean) runs `deque_read` with
a length accessor. The same recovered program charges for a list
in the logical machine and a span in the physical machine. Both
return the input intact. Constant bytes and the loop ordinal use
immutable values.

[`operandInput`](RegScript/CSource/Physical/Source.lean) runs
the recovered `rs_operand`. It reads the selector before resolving
the span. A missing selector fails without reading the workspace.
The [physical model](RegScript/CSource/Physical/Forward.lean) and the
[linked scalar path](sail/WalkExecAllJoinModel.lean) both forward the
value without a length charge.

Both borrowed and computed values pass through [the destination
program](RegScript/CSourceMemoryServices.lean) recovered from
`rs_write_value`. Its register branch supplies the index
and length bounds to `write_cell`, which can read the same register
it writes. The push branch supplies the bank number and overwrite
flag. [`store_bank`](RegScript/CSource/Physical/Direct.lean)
checks that neither length byte overwrites the source before the copy.
[`forward_eq`](RegScript/CSource/Physical/Write.lean) compares the
whole successor machine with a staged write, including failure.

### What do HASH and CHAIN read?

In the active grammar a short hash is a SHA256STREAM finalization
from the IV. [ActiveVectors](RegScript/CSource/Physical/ActiveVectors.lean)
covers that case, explicit states and framed vectors. The selector
and expanded span counts stay bounded. The 1,024-byte guard in the
earlier HASH model does not apply to SHA256STREAM.

For the earlier HASH handler and for CHAIN, the preimage check comes
too late to justify reading the span table.
[`measured`](RegScript/CSource/Physical/Measured.lean) passes the
initialized prefix from the actual segment read to the
[`total_length` interpreter](RegScript/CSource/Hash/Length.lean).
The [counted loop](RegScript/CSource/Memory/Counted.lean) checks
the index, test and increment. At most 64 spans of at most 520 bytes
give a sum of at most 33,280. Each intermediate LP64 addition is
exact, even when the handler later rejects the preimage.

[`hash_vector`](RegScript/CSource/Physical/Vector.lean) executes the
packed branch recovered from the typed body. The [field reader](RegScript/ReleaseHashFields.lean)
adds one to the low five bits to obtain a width from 1 through 32.
The high three bits give an inline selector count from 1 through 7.
Zero requests a second byte, which must be zero or greater than 7.
The [bounded scanner](RegScript/CSource/Hash/Fields.lean) checks the
selector extent. Execution passes the count directly to the segment
loop and checks both selector and expanded span limits. An oversized
preimage fails before the digest debit, after the segment debits. A successful digest precedes the two separate receipt updates
and the write of the requested prefix. [`Digest.digest`](RegScript/CSource/Hash/Digest.lean)
checks the null test and the arguments loaded on the call path. A
missing provider returns false. The release proofs supply a provider
from the VM context and require the algorithm's full output width.

The [CHAIN input decoder](RegScript/CSource/Hash/ChainInputs.lean)
extracts the state marker, witness width mask, resident size limit and
digit selector range from the C handler. The [physical action](RegScript/CSource/Physical/ActiveChain.lean)
reads all four fixed bytes before resolving the state. A witness draw
consumes exactly the encoded node size, even at zero rounds. An indexed
start requires a loop ordinal and an in-bounds byte. Copying the byte
before reading the prefix allows a provider to release the digit span.
A resident state longer than 32 bytes fails before any digit access.
The proof shows why the final size check in the instruction model also
rejects every such state.

For `CHAIN`, [`rounds_eq`](RegScript/CSource/Hash/ChainCall.lean)
uses the comparison of the full start index with the end byte to
justify narrowing to `unsigned` and subtracting. The same decoder
recovers the three unsigned arguments of each call separately.
For example, when `start = 3` and `end = 5`, the two calls in the
[portable loop](RegScript/CSource/Hash/Portable.lean) see the following
spans after the fixed prefix.

| Round | Counter at width two | State span |
| --- | --- | --- |
| 3 | `00 03` | Original input |
| 4 | `00 04` | First `state.len` bytes copied from the preceding digest |

At most 62 prefix spans leave two slots for these references.
[`digest_chain`](RegScript/CSource/Hash/ChainLoop.lean) proves the
loop for every admitted positive range and arbitrary initial output
bytes. The [counter store](RegScript/CSource/Hash/Scratch.lean)
shared with `PATH` preserves the preceding zeros. Each round
digests into a separate temporary before copying the result prefix.
The suffix of the output stays unchanged. A failed digest aborts.
With equal endpoints the helper would leave the whole output untouched.
The [caller](RegScript/CSource/Physical/ChainTail.lean) pays and forwards
the saved span without calling either service.

The public proofs select the portable branch. The handler theorem
also accepts a host accelerator satisfying [`ChainCall.Agrees`](RegScript/CSource/Hash/ChainCall.lean)
on admitted positive ranges. An installed callback returning false
aborts without a fallback. Its implementation, the digest algorithm
and the mapping of borrowed spans to separate C buffers remain host
obligations. The loop and handler interpreters are handwritten for
the statement forms recognized by their decoders.

### Can CHAIN push a value it just removed?

Yes. The [one-slot test](../demo/test_register_deque.py) uses the
only bank slot as the initial state. A plural selector then consumes
that same slot as a prefix segment. With equal start and stop values,
the machine pays for the instruction and writes all nine bytes back
to the original address without calling a hash provider.

The [slot proof](RegScript/CSource/Bank/Slots.lean) ignores only the
counts. The entire arena, bank order, offsets, shapes and ring heads
must agree. The [segment loop](RegScript/CSource/Physical/Segments.lean)
preserves that equality and the registers over any successful prefix
read. The saved pointer had to name a live value when it was read.
The write proof can therefore use the old descriptor for the source
and the new count for the destination. This argument needs no runtime
copy of the old table.

[`ChainTail.result_eq`](RegScript/CSource/Physical/ChainTail.lean) proves the
early return agrees with executing zero rounds and adding zero hash
work. [`writeResult`](RegScript/CSource/Physical/Result.lean) forwards
the original pointer in that branch. A positive round count supplies
a computed result instead. A failed read, debit or digest prevents
the write.

### Does a zero-depth PATH always forward its node?

Only when the leaf flag is clear. Then the height loop is empty and
[`path_result`](RegScript/CSource/Physical/Path.lean) proves the
writer can reuse the input span. The stream selector supplies immutable
bytes. A register or bank selector keeps its pointer. Setting the high
bit still hashes the leaf at height zero and writes a computed result.

[`PathLoop.run_eq`](RegScript/CSource/Hash/PathLoop.lean) proves
that the loop interpreted from the [selected handler](RegScript/CSource/Hash/PathCode.lean)
agrees with the reference walk for arbitrary initial bytes in the
eight-byte address and 32-byte current node.
The [leaf step](RegScript/CSource/Hash/PathStep.lean) hashes four
spans. Each parent hashes five. The old index chooses the side of
the sibling, then the shifted index supplies the parent address.
For example, index 5 places the sibling on the left and encodes 2
in the parent address.

At every admitted depth up to 127 the proof tracks the sibling
offset, the height store and the [scratch bounds](RegScript/CSource/Hash/PathBuffers.lean).
Digest failure aborts. On success the address suffix beyond `width`
and the node suffix beyond `size` retain their initial bytes. The
proof also tracks which buffer supplies the result, even when the
digest prefix happens to equal the input.

The [paired test](../demo/test_register_deque.py) toggles the leaf
bit at depth zero. Both programs read the newest bank value and push
their result into the same bank. The test checks the new bytes, the
original slot and the hash counters in both cases.

### Can two SIGHASH bodies decode to the same settings?

Only if their normalized Clang trees are equal. The [generator](RegScript/Verifier/Programs/Value.lean)
takes six fields covering the cost, the two flag ranges, the adjusted
index and the result width. The [reader](RegScript/CSource/Value/Sighash.lean)
checks the statements independently, then renders the recovered
fields and compares the entire tree. `decode_unique` applies to
every successful read. The converse, `decode_iff`, holds for every
combination of the [supported integer literals](RegScript/CSource/Value/Operands.lean)
with the second range starting at `0x81`. It says the reader
accepts exactly the tree the generator builds from those settings.
The release checks separately fix the six numbers.

[`release_iff`](RegScript/CSource/Value/Agreement.lean) compares
that reader with the general parser. For any typed input tree, the
reader returns the release settings exactly when the parser returns
the record found under `sighash` in the imported verifier. This
additional check runs in the Lean kernel. It does not add a second
parse to opcode execution.

These checks serve different purposes. Changing the final source to
row zero in both Lean and C keeps the two versions in sync. The
independent statement check rejects that change because the span
must use `index`. Changing the charge to eight ticks instead is
valid syntax. The release pricing proof rejects it.

### What does SIGHASH copy on a cache hit?

The same row it would copy after a successful miss. For example,
flag `0x83` selects row six, the last 32 bytes of the 224-byte
`digests` array. The [handler](RegScript/CSource/Value/Sighash.lean)
checks that the cache test, callback destination, bit update and
final span all use the same index. The [lookup](RegScript/CSource/Value/Cache.lean)
checks the promoted mask operations and returns the row and updated
cache. An invalid flag or failed callback prevents the write.

The [array proof](RegScript/CSource/Physical/Digests.lean) includes
stale rows. `install_byte` gives the byte at every offset after a
successful callback. `select_image` shows that changing sites keeps
all the bytes. Clearing the flags forces the next access to refill
the selected row. The callback contract requires a successful call
to supply exactly 32 bytes and leave other storage alone.

[`writeDigest`](RegScript/CSource/Physical/Sighash.lean) presents the
array as a separate block for the duration of the write. The
[copy proofs](RegScript/CSource/Physical/DigestCopy.lean) compare the
entire resulting register file or bank arena with a write of the
logical digest. The [C test](../interpreter/conformance.py) fills all
seven rows at two sites. It reselects each site, pushes the hits into
bank zero and checks every byte and the callback count.

### Which memory results feed the public entry proofs?

Follow the [imported entries](RegScript/CSource/Public/Release.lean)
or the [resident entries](RegScript/CSource/Public/Resident.lean)
through the [physical effects](RegScript/CSource/Physical/Effects.lean)
and [bank opcode selection](RegScript/CSource/Physical/Lowering.lean).
Both pooled and standalone proofs use the admitted extent, native slot
read, group capture, six direct handlers, whole-block payload copy,
computed register write and combined batch replay. They also use
the saved batch pointer and whole-file comparison above. Observing
a receipt alone can miss a stray write to an unused byte.

The [earlier entry audit](RegScript/CSource/Public/Release.lean) follows
references in RegScript proof and definition bodies from each of the
four entries. It fails the build if an entry loses any of the three
switch projections, any of the ten value helpers' source and decode
proofs, either integer reader or writer execution proof, the `PATH`
leaf proof, the SIGHASH row writer or a listed memory dependency.
It also requires the physical span bounds, length and digest helpers,
`HASH` execution, `CHAIN` subtraction and call selection, and the
positive portable loop proof. It requires successful decoding of all
seven parameterized hash helpers and
the `PATH` sibling byte count, pricing, buffer and loop proofs.
The empty `CHAIN` helper is checked separately because the handler
bypasses it.

For `policy.c` each entry must use all ten field readers, both
unsigned execution proofs, the five imported arithmetic records,
and the proofs of high multiplication, conversions and callback
arguments. The partial-write bound on the unused suffix is a
separate result, since callers observe the written prefix.
The reader agreement lemmas are checked separately. Review the
theorem statements and their mapping to C to judge what the
connection establishes.

The axiom audit also checks independent results. For instance,
[`put_preserves_span`](RegScript/CSource/Physical/Borrow.lean) shows
a named register write preserves a borrowed bank payload.

Review the mapping of C operands to spans, the lifetime of host
buffers and their separation from scratch storage. The proof models
byte blocks and typed fields separately. It does not run the whole C
program on a single C heap or verify compiler output.

### What connects the repeat fee to the counter stores?

The [charge decoder](RegScript/CSource/Charge/Decode.lean) reads
`units`, `debit` and `charge_repeat` from Clang. The
[round-trip proof](RegScript/CSource/Charge/RoundTrip.lean) covers
every debit statement list under each supported cast convention.
It follows that two lists with the same typed tree under one convention
are equal. The size expression grammar admits the rounding literal
one. The repeat test grammar admits eight-byte units. The proofs
cover these fragments of the generator.

[`repeatDebit_work`](RegScript/CSourceCharge.lean) connects the
executor's optional machine result to the fixed-width work counters.
The same short-circuit evaluator rejects a zero length before the
debit. For a nonempty body it charges the rounded number of eight-byte
units. The word calculation is exact for all 256 repeat lengths on both
32-bit and 64-bit `size_t`. The executor discards a failed machine.
`repeat_eq` separately checks that a failed charge preserves the two
counters. The surrounding release model still assumes LP64.

A separate [mutation run](check_source_changes.py) changes both the
rounding formula and its local reduction lemma. It also credits the
remaining balance in place of the spent counter. The generator and
Clang must agree on these changes. `spanUnits_exact`, `debit_eq`
and `repeatDebit_eq` must detect them in the accounting proofs.

### Where can C hash pricing disagree with natural numbers?

Consider a chain with zero rounds. Lean evaluates `0 - 1` on
natural numbers to zero. C evaluates `rounds - 1` in `unsigned int`
and gets 4,294,967,295. Assigning that result to a 64-bit `size_t`
preserves the large value. The guard in `rounds ? rounds - 1 : 0`
matters even when the formulas look identical in Lean.

The [price reader](RegScript/CSource/Charge/Price.lean) decodes
expressions, helper calls and local bindings. It accepts a function
only if reconstructing the typed tree gives the entire imported
declaration. [Recovery](RegScript/CSourceCompute.lean) checks all
seven functions in [hash.c](../interpreter/hash.c) against their
[Lean programs](RegScript/HashPricing.lean). The [mutation test](check_source_changes.py)
removes the guard and regenerates C. Tree recovery and the
natural-number equations still succeed. `declared_chain_safe` fails
because zero rounds can now reach the subtraction.

A declaration can also change the price without changing an expression.
For example, `declared_chain_work(0, 0, 1, 32, 10)` costs 12 ticks.
Exchanging the width and rounds parameters would charge 3. The
[natural-number](RegScript/CSourceCompute.lean) and [fixed-width](RegScript/CSource/Charge/Hash.lean)
interpreters both bind the caller's values to formals in the order
read from C. `Compute.signatures` checks all seven parameter lists
independently, including cases where exchanging two terms would
preserve their sum.

The [word interpreter](RegScript/CSource/Charge/Arithmetic.lean)
uses the common type of each operation in the [tree](RegScript/HashPricingTrees.lean).
It evaluates every initializer and only the selected conditional
arm. The [bounds proofs](RegScript/CSource/Charge/PriceBounds.lean)
exclude division by zero, subtraction below zero and intermediate
results outside the nonnegative range of a signed 32-bit integer.
That range makes all the integer casts exact. [Helper calls](RegScript/CSource/Charge/Hash.lean)
use the recovered `blocks` body and [`units` arithmetic](RegScript/CSourceCharge.lean).
These calculations cover 32-bit and 64-bit `size_t`. The surrounding
release proof uses LP64.

| Caller | Where the bound comes from |
| --- | --- |
| Earlier `HASH` | A successful [segment read](RegScript/CSource/Memory/Bounds.lean) produced at most 64 spans. The length guard precedes the debit. |
| `CHAIN` | The guard leaves room for two more spans and caps the preimage at 1,024 bytes. The stop byte limits the loop to 255 rounds. [Receipt arithmetic](RegScript/CSource/Charge/Receipt.lean) checks the product before narrowing it. |
| `PATH` | The [physical handler](RegScript/CSource/Physical/Path.lean) reads a prefix of at most 520 bytes. Two counters and two nodes add at most 80 bytes. The [length and price proofs](RegScript/CSource/Charge/Path.lean) check the unsigned products, LP64 sums and receipt conversion using this read. `before_guard` covers both pricing branches even for prefixes up to 4,000,000 bytes. |

[Instruction agreement](RegScript/ReleaseOrdinary.lean) connects
the declared debits and block counts to the executable specification.
The [physical counters](RegScript/CSource/Physical/Effects.lean) track the
32-bit projection of the cumulative totals. The correspondence still
depends on Clang's typed import, the interpretation of the restricted
operators and calls, and the host digest contract.

### How does the physical machine compare with the specification?

The current [wrapper](RegScript/CSource/Directory/Plan.lean) scans
main with `walk`, clears the declared ages in the workspace and
executes with `run_deque_main`. Its allocation request covers the memory
slots alone. [`cursor_storage`](RegScript/CSource/Directory/CursorStorage.lean)
establishes the separate bounds.

The [physical body](RegScript/CSource/Physical/Body.lean)
uses the imported tests to decide whether a scan returns early,
rejects, or proceeds to allocation. The [main walk](RegScript/CSource/ExecRange/Declared.lean)
uses the completion test on the execution status. On completion the
physical body checks exhaustion of the stream. After a successful
reservation it must also discharge storage on every exit, including
an invalid walk or unread stream bytes.

The [imported call](RegScript/CSource/Directory/Plan.lean) supplies
the argument to `free`. [`BatchCursor.release_eq`](RegScript/CSource/Batch/Release.lean)
proves it is null for resident storage and the allocation base for
separate storage. An early scan exit or a failed allocation skips that
call. The [report theorem](RegScript/CSource/Physical/Demand.lean)
requires a defined result even for rejection. A missing walk step or
an invalid free would prevent the model from producing that result.

The [storage statements](RegScript/CSource/Directory/Storage.lean)
select resident cells, `malloc` or `calloc`. For the release workspace
of 15 to 1,015 slots of 520 bytes each,
[`storage_bounds`](RegScript/CSource/Directory/Bounds.lean) shows the
offsets fit and the bank request is at most
520,000 bytes. An allocation request is positive. When the wrapper
uses the existing payload, the span fits after the 15 registers.
The end offset including the host's payload offset is bounded by the
byte count passed to `malloc` by the imported constructor.
[`cursor_bounds`](RegScript/CSource/Directory/Bounds.lean) locates each
cursor byte in the workspace array of 255 `uint32_t` entries and
proves its block differs from the one used for bank storage. The [bank span proofs](#does-a-slot-fit-in-the-allocation-this-program-actually-requested)
bound offsets relative to the selected bank base.

[`reserve_bank` and `reserve_table`](RegScript/CSource/Batch/Memory.lean)
relate the bank reservation to the table view, including allocation failure.
On success, the actual bank bytes already provide the fresh table.
[`array_zero`](RegScript/CSourceDeclaredWorkspace.lean) uses the
imported `calloc` choice to prove that fact for a live array.
The [request rule](RegScript/CSource/Batch/Request.lean) computes
the bank size alone. An ordinary bank uses resident
storage through exact capacity. One byte over requires `malloc`.
Any live array requires `calloc` even if there is room. The
[physical proof](RegScript/CSource/Physical/Demand.lean) checks
admission and scan completion before identifying a denied
request. Early rejection and a scan success marker both skip it.
Every denied request has a size from 1 through 520,000 bytes and
a null allocator reply at that size.

The proof extends the allocator to a total function only to reuse
the receipt comparison. `reserve_supplied` shows that this extension
preserves the exact bytes of every successful reservation. The
failure branch uses the actual reply. The receipt-only comparisons
below still require enough memory.

For the earlier instruction set, [`pooled_eq` and `standalone_eq`](RegScript/CSourceReleaseVerifier.lean)
compare the physical machine model with the executable interpreter. They cover acceptance and receipts under the resident
workspace contract. [`pooled_receipt`](RegScript/CSourceReleaseAccounting.lean)
also proves that ticks spent plus ticks remaining equal the starting
balance on success. The table identifies where to review the
major steps of the [release build](RegScript/Release.lean). A single
result can depend on several kinds of source check.

| Code to inspect | What determines the model | What to review |
| --- | --- | --- |
| [Workspace](RegScript/CSourceDeclaredWorkspace.lean) and [directory](RegScript/CSourceReleaseDirectory.lean) | The imported loops supply bank layout, initial counts, lengths and alias copies. The wrapper supplies both the storage guard and allocator choice. `reserve_table` checks the resulting bytes. | Inspect the caller's workspace availability, 520-byte cells, allocation and span separation. |
| [Control flow](RegScript/CSourceDriver.lean) | [WalkControl](RegScript/WalkControl.lean) supplies the C generator. The [evaluator](RegScript/CSource/Walk/Evaluation.lean) runs the recovered step body. | Review the interpretation of typed operations, helper effects and slot backing. |
| [Bank access](#how-does-a-bank-write-reach-a-byte-range) | The recovered instruction, selector, ring and slot programs determine which bytes are read or overwritten and when to debit. | Review the fixed statement semantics, pointer backing, initialized lengths and aliasing during a copy. |
| [Batch calls](#why-can-a-batch-safely-replay-its-payload) | `replay_eq` relates the wire replay and decoded schedule under shared services. | Review cursor backing, service effects, saved ordinals and the mapping of bank ages to live cells. |
| [Framing](RegScript/CSourceReleaseFrame.lean) and [header dispatch](RegScript/CSourceReleaseHeader.lean) | The [joint decoder](RegScript/CSource/Header/Program.lean) checks the imported header, including all instruction arms. | Review the interpretation of fixed statement patterns, the physical reader, helper effects and the projection of discarded states. |
| [Frame entry](RegScript/CSourceExecuteControlEnter.lean) and [charging](RegScript/CSourceCharge.lean) | Imported trees supply the visit count, arm limits, condition check, fee expression and counter operations. | Review the frame and machine layouts, caller-provided storage and the correspondence between service arguments and live memory. |
| [Base and hash routing](RegScript/CSource/Dispatch/Base.lean) | `switch_projection` checks both switch bodies. The routing proofs cover every four-bit selector. | Inspect the enum values, argument order and the effects of each helper. |
| [Policy dispatch](RegScript/CSource/Dispatch/Policy.lean) | The typed switch supplies the labels and arm bodies. `route_eq` checks every byte. | The enum values come from the C headers. Each selected handler needs its own effects argument. |
| [Arithmetic](RegScript/CSource/Policy/Arithmetic.lean) | `IR.parseSwitch` reads the typed preamble. `IR.eval` and `IR.perform` interpret word operations and short-circuit writes. `run_eq` checks the result for every selector and service state. | Inspect operand widths, service call shapes, enum values and the handling of a failed second write. |
| [Word operations](RegScript/CSource/Policy/WordBytes.lean) | The evaluator uses the [recovered orders](#can-two-incorrect-byte-orders-still-round-trip) and shift counts. `read_eq` and `write_eq` cover both byte orders. | Review the bounds on the caller's buffers and the loop indices. |
| [Hash charges](#where-can-c-hash-pricing-disagree-with-natural-numbers) | Recover all seven helpers, evaluate at the C integer widths and compare the declared debits and block counts with the specification. | Review the typed tree, caller and helper interpretation, and the host contract. |
| [Entry debit](RegScript/PooledEntry.lean) | [`invoke_eq`](RegScript/CSource/Declared/Run.lean) compares the imported size and divisor, LP64 unit cost and debit with `atEntry`. | Review the helper models and the bounded span supplied by the caller. |
| [Transaction reservation](RegScript/CSource/Reserve/Entry.lean) | Interpret the [Clang loop and stores](RegScript/CSource/Reserve/Plan.lean). [`reserve_eq`](RegScript/Admission.lean) gives the sum and resulting balances on resolved inputs. | Review the record backing and [reader primitives](RegScript/CSourceReaderCore.lean). |

## Host and Nano

The active [public entry](RegScript/CSource/Public/Active.lean) compares
the resident and scheduled verifiers with available workspace. The
following allocation results use the earlier instruction set.
[`BaseMode.verifyZstd_eq`](RegScript/BaseModeProof.lean) combines the
resident decoder and verifier proofs. Both sides use the same
[transaction wrapper](RegScript/ReleasePresented.lean).
The [host observation](RegScript/CSource/Public/Observation.lean)
comes from the imported pooled call. Lean proves the call exits with
both a balance and a receipt, even when the verdict is false. The
host uses this proof to extract the observation. The host authenticates
before calling. That comparison fixes the finish reply to true.

[`resident_transaction` and `scheduled_transaction`](RegScript/CSource/Public/Transaction.lean)
cover a fresh workspace around a single input. The [presentation](RegScript/CSource/Public/Presentation.lean)
uses the authenticated decoded bytes for execution and the original
item length for admission. A failed reservation yields a zero host
observation and a nonzero workspace error. The scheduled case compares
the separate [execution-read check](RegScript/ExecutionVerifier.lean)
with the integrated reader before determining whether execution can
reach a bank request.

[`Public.Pool.transaction`](RegScript/CSource/Public/Settlement.lean)
wraps the entire transaction in one workspace lifetime. The host verifies all headers
and charges effective weight before any execution. The [second pass](RegScript/CSource/Public/Pool.lean)
skips unrelated inputs, supplies each participating input’s own
allowance and stops on the first failure. An allocation
failure discards all transaction receipts and leaves the error for
the host. Otherwise the result agrees with `Scheduled.transaction`,
including the weight remainder and ordered receipts on
success. `denied_bounds` bounds the input index and byte count.
`available` excludes this failure when all bounded requests succeed.

The host supplies the next payload contents and allocator replies
after each accepted spend. The model re-reads the width and slot
count from the returned control fields. It leaves the concrete heap
and the host's handling of a resource error to the caller.

[`resolve_committed`](RegScript/ReleaseHost.lean) proves that a successful
raw or decoded candidate satisfies the supplied commitment predicate.
Review the predicate, the [signature context](RegScript/ReleaseSpend.lean),
the spent outputs, the original transmitted length and the initial tick
balance. A shared mistake in these inputs can leave the equality true.
The application must supply matching hash, signature and curve services,
including any accelerated `CHAIN` implementation.

[`Public.active_scheduled`](RegScript/CSource/Public/Active.lean)
covers both sizes of compact Zstd. The [transport](RegScript/ZstdTransport.lean) compares
the size query and resident or paged C entry model with the wire rules.
[`resolve_iff`](RegScript/ReleaseTransport.lean) checks both directions
of raw-first authentication with a supplied version and path.
`tapscript_raw` excludes decoding for `0xc0` even when a decoder would
succeed. Unassigned versions permit both forms. For `0xda`,
`authenticate_scheduled` identifies the exact witness item supplying
both the authenticated program and the tape after a raw miss. The
leaf commits to the program. Different valid tapes can present it.

For P2 the [source side](RegScript/CSource/Public/Active.lean) adds a
byte-at-a-time host check before publishing the resident C receipt.
The corresponding [instrumented replay](RegScript/ExecutionActive.lean)
fuses the checks with execution.
Review which fields the [range walker](RegScript/ExecutionRange.lean)
and [batch reader](RegScript/ExecutionBatch.lean) report, including
absolute offsets, skipped branches and visits. An omitted read could
affect both sides. The [trace theorem](RegScript/ExecutionTrace.lean)
separately connects reported reads to a forward slot buffer. The
executable holds the decoded bytes in memory. The proof does not
establish a memory bound for the Base process.

The default CLI uses [`Scheduled.active`](RegScript/ScheduledActive.lean).
`active_resident` compares it with `BaseMode.active` on the same transaction,
witness, paths and budget. The resident verifier rejects scheduled
presentations. Otherwise the observations agree.
[`activeBody_projects`](RegScript/ExecutionActive.lean) proves that one
sequence of logical field reads suffices for every reader, including
readers that can reject. The active frame reader preserves BATCH record
boundaries. Preflight scans both branches and unused routines without
advancing the execution frontier. Structural SUCCESS therefore requires
no execution pages. `activeRun_success` preserves the unrestricted
interpreter’s full state on acceptance. `activeUnrestricted` compares
both success and failure with page constraints disabled.

[`GoodSchedule.Preserves`](RegScript/GoodSchedule.lean) asks for one
replacement tape that preserves execution for every transaction context,
including its path provider. The compressed blocks stay fixed.
[`Layout.shared`](RegScript/ScheduleFootprint.lean) gives a sufficient
condition using the active parser and a bound on program pages.
Its certificate is about scheduling. The host still needs to check
the commitment, funding and validity of the spend.

In the C implementation [`rs_page_read`](../interpreter/pages.c) uses a
copy of the program reader to determine each instruction span before
execution. A batch probes one record at a time, resuming the schedule
after each callee and checking the terminator. The [tree check](RegScript/Verifier/Source/Batch.lean)
covers this generated code. The separate [`rs_page_instruction`](../interpreter/pages.c)
checks the span before visiting any `PROGRAM` source pages.
[`span_reader`](RegScript/ExecutionVerifier.lean) proves the logical
span rule equivalent to byte reads. It does not verify the handwritten
C expiry table, the helper’s selection of source spans or the connection
from those calls to the logical trace. Review this boundary with the
[eviction test](../interpreter/pages_test.c).

The [earlier transaction theorem](RegScript/ScheduledPool.lean) compares the
[imported reservation pass](RegScript/CSource/Reserve/Transaction.lean)
with the [transaction rules](RegScript/ReleasePool.lean). The source
pass supplies C records with the original serialized witness size
and authenticated program. The imported loop reads the declaration
again. [`admitted_cost`](RegScript/CSource/Reserve/Transaction.lean)
specializes that loop to the one authenticated record at the requested
index. The ticks and surcharge agree with the declaration used for
admission, including an explicit zero.

The [active transaction runner](RegScript/ScheduledActivePool.lean) uses
the same admission rules. After admission, a separate pass authenticates
each participating witness and caches only its [selected path](RegScript/ActivePaths.lean).
Review the control byte, sibling order, path depth and association with
the original transaction index. `presentedPaths_register` and
`presentedPaths_other` specify lookup for both input classes, including
unrelated inputs with empty stacks. `activeTransaction_iff` requires
successful verification against that same table in input order.
`active_conservation` checks each receipt against its own allowance.
[`Public.active_transaction`](RegScript/CSource/Public/ActivePool.lean)
uses the native decoder model for reservation, path lookup and execution.
With workspace available, the complete result agrees with the active
transaction runner, including failure and the block weight remainder.

Both sides rely on the host for the correspondence between inputs,
spent outputs and serialized witnesses. A host that labels a RegScript
spend as unrelated bypasses verification. The host checks other spends
and block weight. The [release audit](RegScript/ScheduledProofs.lean)
checks the main proof dependencies for unexpected axioms.

[`NanoBase.active_eq`](RegScript/Nano/Verifier.lean) compares two Lean
implementations with a common resident decoder. [`Headline.source_nano_eq`](RegScript/Headline.lean)
adds the physical model and its assumptions. The separate
[`RawSpend.program_eq`](RegScript/Nano/Program/Receipt.lean) proves the
receipt of a [Lean bit program](RegScript/Nano/Base.lean) against
[`BaseMode.verify`](RegScript/BaseMode.lean), which uses historical 4HALF.
The [CLI](RegScript/Resident.lean) uses the active reader and compact
Zstd for all resident modes. [`RawSpend.Active.staged_program_eq`](RegScript/Nano/Raw/ActivePlan.lean)
specializes the program using actual public input values and the
stream length. The same body works for every stream of that length.
The public-input specialization runs in Lean. The
[scalar execution](RegScript/Nano/Symbolic/ReceiptBody.lean) runs the
resulting gates and decodes all 161 receipt pins. The
[packed execution](RegScript/Nano/Raw/Packed.lean) uses concrete values
between instructions. Its proof relates both executions for arbitrary
inputs. CI runs the packed evaluator over the entire signed corpus and
checks expanded gates on [small cases](RegScript/Nano/Raw/ActiveChecks.lean).

## Compact Zstd

[Clang import](RegScript/CSourceTree.lean) uses C11 with libc
fortification disabled for the decoder. The [recovery proof](RegScript/Zstd/Recovery.lean)
compares the trees of all 31 reconstructed bodies against their
generator projections under one `size_t` choice. That choice governs
both the size of a memory operation and conversions between `size_t`
and `uint64_t`. For instance `read_literals` distinguishes two LP64
configurations by whether a conversion is present.

The [reader](RegScript/CSource/Clang/Import.lean) retains
`AlwaysInlineAttr` on the declaration and checks its position after
the body. The [parser proof](RegScript/Zstd/Parser.lean) recovers
the flag and the normalized program from each expected tree. The [projection](RegScript/Verifier/Trees.lean) distinguishes
the builtin function conversion from ordinary function decay.
`portable_recovered` repeats the import of `floor_log2` with
`Z16_FORCE_PORTABLE` and proves agreement with the shift loop.
This covers the two source implementations. It leaves instruction
selection and the behavior of the compiler builtin to the toolchain.

The [layout checks](RegScript/ZstdLayout.lean) cover eight
record declarations and four explicit limits. The [interface reader](RegScript/ZstdSource.lean)
reads the complete anonymous sequence enum to check the order of
`LL`, `OF` and `ML`. It checks the `Z16Page` callback signature in
the same translation unit.

[Sequence tables](RegScript/BlockPrograms.lean) generate the seven C
arrays. [`seqArray!`](RegScript/Zstd/Tables.lean) reads each static
constant declaration, its extent and its list of typed initializers.
It accepts integral conversions of in-range integer literals with
an optional unary minus. It rejects implicit zero filling and values
that would wrap. The [table proofs](RegScript/ZstdSequences.lean) compare
each entry with the generator. The [native decoder](RegScript/ZstdNativeSequences.lean)
uses the imported values at their C widths. The [wire tables](RegScript/Zstd/Sequence/Codes.lean)
specify the counts and extra-bit widths independently and derive each
length base from the previous code's range. `sequence_casts` checks
all seven arrays against these tables, including negative counts.
Swapping the first two literal-length frequencies in both the generator
and C would preserve their sum and still fail this check.

The [negative tests](check_source_changes.py)
change the alphabet order, page owner count, a frequency, a table
extent and an eight-bit initializer.

### Can a sequence index an uninitialized table?

In `compressed_block`, C indexes the three FSE tables before checking
the offset symbol. It also uses the literal and match symbols to read
two base arrays and two bit-width arrays. Lean uses checked lookups
for these operations. An equality proof on successful decodes alone
would leave open what happens on malformed input.

[`Sequence.lookups`](RegScript/Zstd/Sequence/Blocks.lean) covers
all seven lookups at entry to a sequence. It also checks that each
selected `Z16Entry` survives storage with a 16-bit base, 8-bit symbol
and 8-bit field width. The proof requires a parsed header and the
preceding transitions. The current sequence can fail.

1. [Table selection](RegScript/Zstd/Sequence/Tables.lean) carries the
   [FSE initialization proof](RegScript/ZstdFseState.lean) through
   defaults, a single symbol, a custom table and reuse. A default table
   can cover fewer symbols than its alphabet. For example, the offset
   default has 29 counts for an alphabet of 32.
2. The [header](RegScript/Zstd/Sequence/Header.lean) reads the first
   indices in literal length, offset, match length order. Each index
   falls inside the initialized prefix of its array.
3. The [transition](RegScript/Zstd/Sequence/Step.lean) reads literal
   length, match length, then offset. For each entry the new index is
   `base + suffix`. The suffix is below `2^bits` and
   `base + 2^bits` fits the initialized prefix.
4. The [prefix proof](RegScript/Zstd/Sequence/Loop.lean) advances after
   each successful native command. The count decreases even if all
   fields are zero bits wide. A successful nonterminal block passes valid
   tables to the next block. A raw block, a repeat-byte block or a
   section without sequences keeps the previous tables.

These bounds are for the native Lean model. They assume the typed
workspace provides the declared arrays. The connection between the C
loop and the model still needs review.

### Which distances can a repeat code read?

With no literals, offset code three means “previous distance minus
one”. Evaluating both arms of the C conditional would read a fourth
entry from a three-word array. The [interpreter](RegScript/Zstd/Resolve.lean)
evaluates only the selected arm and checks each array access.
`Resolve.run_eq` proves that the recovered `resolve_offset` body returns
the expected distance and writes the expected three words. It covers
positive 32-bit codes and 32-bit histories with a positive first entry.
If the previous distance is one, the helper returns zero. The caller
rejects that distance.

[`Sequence.offsets`](RegScript/Zstd/Sequence/Blocks.lean) starts with
the decoder's initial history. Each successful command passes its
updated history to the next command, and each complete nonterminal
block passes the history to its successor. The bounds hold on entry
even if the command fails. For a successful command, the offset symbol
and its extra bits give the recovered helper the exact code needed to
reproduce the distance and next history. The proof requires no later
copy to succeed.

[`Sequence.command`](RegScript/Zstd/Sequence/Blocks.lean) substitutes
the recovered helper into the [native command](RegScript/ZstdNativeSequences.lean).
The entire optional result agrees, including rejection before the
call and a zero distance afterward. This comparison stops before
literal and match copies. In particular, it does not specify which
provisional bytes a paged C decoder may emit before reporting failure.

### Can a failed size query write to the caller?

[`Prefix.z16_size`](RegScript/Zstd/Prefix/Size.lean) parses both
declarations under the recovered decoder layout. For every nullable
input and destination, it proves the return value and the optional
store together. A failed query performs no store. A successful query
writes the size once. Checking that size alone cannot validate the
compressed payload.

The [interpreter](RegScript/Zstd/Prefix/Run.lean) distinguishes an
unsupported or undefined operation from a C rejection. The [prefix
proof](RegScript/Zstd/Prefix/Read.lean) rules out the former and
checks the returned size, residual payload and nullable schedule.
It covers truncated CompactSize values, nonminimal encodings and
[unused schedule bits](RegScript/Zstd/Prefix/Tape.lean). Extended
sizes run the recovered [little-endian readers](RegScript/Zstd/Prefix/Little.lean),
including the nested call at `p + 2` in `le32`. The proof
assumes backed spans whose lengths fit `size_t`, separate writable
input and tape objects, and a writable destination when supplied.

### How does an FSE header become a table?

Start with [`Header.Fse.read_fse`](RegScript/Zstd/Header/Table.lean).
For every byte string, a maximum table log at most 9, an alphabet of
at most 53 symbols and room for `2^maxLog` entries, the recovered
reader and builder agree with `nativeReadFse`. Success gives the same
table and remaining input. Rejection gives no table. The outer
`some` in the conclusion says execution stayed within the operations
supported by the interpreter, even on a rejected input.

1. [`read_field`](RegScript/Zstd/Header/Read.lean) reads up to ten
   bits at a valid cursor. On truncation the buffer contains all
   available bytes and the output word is unset.
2. [`run_eq`](RegScript/Zstd/Header/Loop.lean) follows the signed
   counts, optional extra bits and runs of zeros. A failed read can
   leave the log initialized. The reader advances the caller's input
   cursor only when it can hand a distribution to the builder.
3. [`builder_valid`](RegScript/Zstd/Header/Mass.lean) proves that
   the counts fill exactly the table, including one slot per rare
   symbol. This discharges the builder's preconditions for each
   successful header.
4. [`build_fse`](RegScript/Zstd/Build/Table.lean) runs all three
   passes of the recovered body. It initializes the rare symbols,
   scatters the others and fills the transition entries. The table
   is independent of prior symbol bytes. [`predefined`](RegScript/Zstd/Build/Defaults.lean)
   also checks the three distributions used by sequence mode zero.

[`read_fse_agrees`](CheckSailImage.lean) adds a direct comparison
with the linked RISC-V instructions. The [Sail proof](sail/README.md#what-does-the-linked-fse-proof-cover)
covers both the reader and its nested builder through the return to the
caller. It compares the published cursor and the actual table bytes
on success, and the false result and unchanged cursor on failure.
The [readback proof](sail/Zstd/Build/Observe.lean) checks the cursor,
log and entries in the returned Sail state. On truncated inputs the
reader may reject with a different local bit buffer.

The CPU and mapped memory must meet the [reader](sail/ZstdFseReader.lean)
and [storage](sail/Zstd/Build/Return.lean) conditions. The reader
lemma assumes the byte and ABI effects of `memset` at its call site.
The [public decoder proofs](#compact-zstd-in-the-release-image)
supply them by executing the [linked fill loop](sail/Libc/Fill.lean).

### What does the decoder comparison establish?

[`Native.decode_eq`](RegScript/ZstdNativeDecode.lean) compares the native
model with the wire model on failure, output and sequence trace.
The strength of the link to those models varies by operation. For
example, `page_slot` evaluates the reader expressions and the FSE
proofs execute the recovered loops. The surrounding block and literal
code still relies on separately written operations in the native
model. The [Sail entry proofs](#compact-zstd-in-the-release-image)
independently compare the linked portable image with the ABI results.
They apply to those bytes and leave compiler correctness for other
builds and the SIMD implementation outside the claim.

| C functions | Lean model and review focus |
| --- | --- |
| `page_slot`, `destination`, `advance`, `emit_literals`, `emit_paged_match` | [Output](RegScript/ZstdNativeOutput.lean) runs the generated slot program described above. Inspect owner installation before reads, fragmentation and callback timing. |
| `copy_match`, `copy_ends` | [Copying](RegScript/ZstdCopy.lean) uses the same thresholds in the C rendering and width choice. Inspect the fixed loop, addresses and `memcpy` preconditions. |
| `take`, `le16`, `le32`, `floor_log2`, `start_bits`, `smaller` | [Primitives](RegScript/ZstdPrimitives.lean) model backed spans, byte order, bit positions and integer widths. |
| `read_prefix`, `z16_size` | The [size query](RegScript/Zstd/Prefix/Size.lean) runs both parsed bodies and proves their agreement with [admission](RegScript/ZstdPrefix.lean). The caller applies the expansion limit. |
| `read_field`, `build_fse`, `read_fse` | [Recovered header and table loops](#how-does-an-fse-header-become-a-table) agree with the [native FSE model](RegScript/ZstdNativeFse.lean) under the profile and storage bounds. |
| `read_weights`, `read_huffman`, `read_literals`, `copy_literals` | [Entropy tables](RegScript/ZstdNativeEntropy.lean) and [literals](RegScript/ZstdLiterals.lean) cover weights, table writes, split requests and stream ends. The block model combines literal requests into one. |
| `look`, `field`, `resolve_offset`, `sequence_table`, `compressed_block` | [Sequences](RegScript/ZstdSequences.lean) and the [native loop](RegScript/ZstdNativeSequences.lean) cover word reads, recent distances, table reuse and immediate copies. Check state updates on errors. |
| `decode`, `z16_decode`, `z16_decode_p2`, `z16_plan` | The [block loop](RegScript/ZstdNativeDecode.lean) tracks produced bytes and final-block checks. The [entry models](RegScript/ZstdABI.lean) interpret caller capacities, null buffers and visible results. |

The [entry proofs](RegScript/ZstdABI.lean) include [P2 page replay](RegScript/ZstdPhysical.lean)
and [match lifetimes](RegScript/ZstdPlan.lean). Review callback ordering
and page reuse. The visitor must read each page before reuse and the
caller must discard provisional output on failure. The [resident decoder](RegScript/ZstdHost.lean)
rejects scheduled candidates. The [active scheduled path](RegScript/ScheduledActive.lean)
additionally enforces VM reads. [`ActiveTrace.physical`](RegScript/ExecutionTrace.lean)
relates those reads to the actual pages even with arbitrary initial
buffer contents. [`repack`](RegScript/ScheduledRepack.lean) proves a
greedy replacement exists for a successful scheduled spend.
The [transaction proof](RegScript/ScheduledTransactionRepack.lean) uses
the selected input’s own allowance. Under a raw commitment miss on
the equal-length replacement it preserves the full authenticated path
table, every receipt and the final block weight balance. It does not establish any particular
encoder's output or an execution bound for a relay node.

## Historical 4HALF

[`native_slots`](RegScript/FourHNativeSlots.lean) compares Clang's
evaluated C++ length and distance arrays with the wire tables.
[`copy_source`](RegScript/FourHNativeCopy.lean) checks the rendering of
the same copy schedule that Lean runs. Review the address interpretation
and the fixed loop surrounding the copies. The [driver](RegScript/FourHNativeLoop.lean)
checks a template against [four_h.cpp](../studies/stark/ladder/four_h.cpp)
and uses its parameters in a handwritten loop.
[`nativeDecode_eq` and `decodeABI_eq`](RegScript/FourHNativeDecode.lean)
cover arbitrary initial output bytes and the caller's capacity checks.

## Reviewing a change

Run the checks from `lean/`. A kernel replay uses the imported terms
already on disk. Rebuild first so a source edit reaches the kernel.

- [ ] **Source coverage.** Run `lake exe generate_c --check` and
  `lake build RegScript.Release`. Inspect the active platform and
  preprocessor branches. Clang supplies the typed syntax. Check that
  the projection retains the detail the proof needs.
- [ ] **Behavior.** Trace one changed load, store or rejection through
  the [public proof](RegScript/CSource/Public/Release.lean) to its
  execution theorem. Check whether the two sides share the definition
  under review. Run `python3 -B check_source_changes.py` for coverage
  and mutation tests, then `lake env leanchecker --fresh RegScript.Release`.
- [ ] **Caller obligations.** Check [available storage](RegScript/CSourceDeclaredWorkspace.lean),
  buffer separation, ABI, C shifts and overflow. Review the host's
  authentication, hash and signature services and successful cleanup.
  For P2, check decoder match lifetimes and the VM's execution reads. The
  compiler and linked libraries remain trusted for a production build.
- [ ] **Active interpreter.** Run the [theorem and receipt checks](README.md#replay-current-spend-fixtures).
  Confirm the statements still target the public interpreter and the
  comparison includes every signed example.
- [ ] **Observable results.** Add an input that distinguishes the
  changed behavior to the relevant [spend](check_spends.py),
  [Zstd](check_zstd.py), [schedule](check_scheduled.py) or historical
  [4HALF](check_four_h.py) comparison. Follow the
  [release instructions](README.md#checking-the-release-proofs)
  for the build and replay commands.
