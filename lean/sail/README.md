# RV64 instruction checks against Sail

The [full replay](../README.md#checking-the-linked-rv64-helpers) uses
this checkout for the image, the Lean model and the proofs. Run
[check.py](check.py) to build all modules in this directory. Then load
the [image](../CheckSailImage.lean), [pooled](../CheckSailRelease.lean)
and [standalone](../CheckSailStandalone.lean) comparisons with the Lake
release. [HeadlineRV64](../HeadlineRV64.lean) states the resulting
comparisons. A run with `--target` checks only the selected modules and
their imports.

The separate Sail build needs Git, Python 3.9 or later, Clang and the
toolchain in [lean-toolchain](../lean-toolchain). The Clang frontend
uses `REGSCRIPT_CLANG` or `/usr/bin/clang`. The checker caches Git
objects in `build/sail` and by default recompiles every required
module in a fresh directory. The initial fetch needs GitHub access.
To retain a local build, pass `--output build/sail-replay` with a
directory that does not yet exist. The normal Lake build has no
additional dependencies.

CI passes `--jobs 2` to check independent modules concurrently. Each
worker starts only after the module's imports succeed. The local default
is one Lean process. CI also passes `--model-cache build/sail-model`
to reuse compiled upstream `Sail` and `LeanRV64D` modules. Use only a
trusted cache. The key covers both Git pins and the compilation recipe
in [check.py](check.py), the Lean toolchain file, compiler version and
commit, OS and architecture. A cache hit still reads the pinned source
blobs and reconstructs the dependency graph. The checker copies only
the required upstream modules into the fresh build. It always rebuilds
the generated slices, local proofs and verifier image checks. Omit
`--model-cache` for an independent rebuild from source.

## Which image is checked?

For the active `0xda` interpreter, run the [current link checks](#extended-verifier).
The current image contains **12,072 verifier and decoder instructions**
and **41 memory instructions**. [The linker script](../check_rv64.py)
places the [verifier and portable decoder](../RegScript/RV/Verifier/Image.lean)
at `0x10000`. The [memory routines](../../interpreter/rv64/memory.S)
add four entry jumps at `0x40000` and 37 instructions starting at
`0x40020`. The [committed words](Libc/Words.lean) include four zeros
between the jumps and the routines. These reserve addresses for
`malloc`, `calloc`, `realloc` and `free`, which remain external.
The instruction count excludes those slots.

**Execution coverage.** The [entry](../RegScript/RV/Verifier/Entry.lean)
and [batch ID](../RegScript/RV/Verifier/BatchId.lean) checks use the
current image. The [header proof](../RegScript/RV/Verifier/Markers.lean)
checks the SUCCESS path for `5a` and `5b` after group dispatch.
[The linked dispatch](VerifierMarkerDispatch.lean) starts with the group
index and low nibble in registers. It reads the jump target from mapped
memory and reaches the SUCCESS epilogue within 20 instructions.
The [Schnorr decisions](../RegScript/RV/Verifier/Schnorr.lean)
check the callback status and expectation comparisons at the new PCs.
[VerifierDecisions](VerifierDecisions.lean) follows those decisions and
the retired headers on the Sail CPU, starting at the stated internal PCs.
The [Schnorr walker proof](WalkExecAllSchnorr.lean) follows both the
two packed register bytes and the extended selectors through the fee
and the callback. Failure exits before
the verdict byte is read. A completed call checks a literal or
[looks up the register](ExecPolicySchnorrLookup.lean). Only an eight-byte
claim reaches the [little-endian comparison](ExecPolicySchnorrWord.lean).
The [linked loads](VerifierExecPolicySchnorrClaim.lean) and
[walker continuation](WalkExecAllSchnorrCheck.lean) preserve the cells.
The [REDUCE execution proof](WalkExecAllReduction.lean) checks the
[six linked reduction loops](VerifierExecReductionLoop.lean), including
the scalar L1 broadcast and the final result width check.
The [standalone](#what-does-standalone-verification-prove) and
[pooled](#which-pooled-checks-precede-the-deque) proofs follow resident
verification from entry through return. The [directory routines](../../interpreter/scan.h)
are shared with the structural scanner. The [driver](WalkExecLoad.lean)
loads a null page tracker from the verifier table and checks the saved
value before ordinary and batch calls. These proofs exclude execution
of [page probes](../../interpreter/pages.c) with a nonnull tracker.
The [four decoder calls](#what-do-the-paged-abi-proofs-cover)
are separate. The linked kernel excludes the public C host adapter.

## Extended verifier

From the repository root, run these image checks with Clang 21.1.8,
LLD 21 and Unicorn 2.1.4, then follow the [full replay commands](../README.md#checking-the-linked-rv64-helpers).
The latter build the Sail proofs and check the return theorems.

```sh
python3 -B lean/check_rv64.py --check
python3 -B lean/check_rv64_execution.py
```

The link check compares the [flat image digest](../RegScript/RV/Verifier/current.sha256)
and all [instruction words and constants](../RegScript/RV/Verifier/Image.lean).
[VerifierFetch](VerifierFetch.lean) checks instruction fetch and transfers
a linked execution to Sail given the entry registers, RAM coverage and
an exit in the linked model. [Indexed lookup](../RegScript/RV/Verifier/Indexed.lean)
gives the same trace for every fuel and register file while skipping
unrelated blocks during proof checking. [Extension dispatch](VerifierExtension.lean)
covers direct headers, TAPBRANCH and TXGET. All three routes reach
the same call to `rs_extension`. The [stack proof](ExecExtensionFrame.lean)
checks the 3,904-byte frame and restoration of the saved registers.
The [preflight proof](VerifierDequeMain.lean) uses the active bytecode
reader throughout directory, bank and program scanning. It includes
the [extension grammar](WalkExtendedScan.lean) and its failure paths.
[CheckSailImage](../CheckSailImage.lean) proves returns for all four
Zstd entry points against the same link.
The [release execution](../CheckSailRelease.lean) connects
[branching](WalkExecAllBranch.lean), [range execution](WalkExecAllRange.lean)
and the [main walk](WalkExecAllMain.lean) to `Extensions.run`. The proof
uses the [active extension handlers](WalkExecAllExtensionBody.lean) for
the same frames consumed in preflight. The scanner consumes the operands
of an assigned TXGET field even in a skipped arm. The [family D
reader](WalkExtendedTxPrefix.lean) consumes one selector. Selectors
`46–4c` consume one further index byte. Selectors `40–45` and `4d–4e`
take no index. Selector `4f` ends the structural scan with SUCCESS,
even inside an unused routine. Empty ordinary execution still checks
stream exhaustion.
Unicorn separately exercises selected programs with exact and insufficient funding.

## How does a C function reach Sail?

[Readers.lean](Readers.lean) composes the imported C semantics with
[checked linked leaves](Link/Leaf.lean). Each entry requires a proof
that the decoded body embeds at the proposed word offset, including
the branch targets. The caller must establish the register arguments and the reader
contents in RAM. The same theorem then applies in any image for which
[fetch and execution](Link/Image.lean) have been checked.

* `Readers.byte` compares the byte, status and cursor. EOF preserves
  RAM and the previous output without loading the input buffer.
* `Readers.uleb` compares the C loop's status, cursor and optional
  output store to Sail through return, including truncated and malformed
  inputs. Rejection can consume bytes.
* `Readers.take` compares the C span and skip operations. It places
  the C allocation at a nonzero address with a representable one-past
  pointer. A null output skips the borrow. Failure preserves all RAM.
* [`Readers.compact`](Readers/Compact.lean) compares the raw C reply
  and the resulting RAM. A truncated long form consumes its marker.
  A complete nonminimal field consumes its payload, writes the output
  and returns false.

These are conditional statements about corresponding input states. Clang
provides the syntax tree and the restricted C semantics interpret it.
The RV64 byte check remains a separate build step.

## Does Sail decode the same instructions and reproduce the linked bytes?

[SailImages.lean](SailImages.lean) proves a round trip for **2,815 instruction
occurrences across 33 helper images**. For the release link,
[Verifier.lean](Verifier.lean) checks all 12,072 verifier and decoder
words and [Libc/Fetch.lean](Libc/Fetch.lean) checks all 41 memory
instructions. These checks include code after a return.

| Source of bytes | Decoder | Images | Words |
| --- | --- | ---: | ---: |
| [Original helpers](../RegScript/RVImage.lean) | `load` | 2 | 77 |
| [Other leaf functions](../RegScript/RVLeaves.lean) | `load` | 23 | 506 |
| [Linked functions and callees](../RegScript/RVLinkedImages.lean) | `loadLinked` | 6 | 954 |
| [Transaction reservation and readers](../RegScript/RV/Reserve/Image.lean) | `loadLinked` | 1 | 200 |
| [Literal loader and entropy callees](../RegScript/RV/Load/Image.lean) | `loadLinked` | 1 | 1,078 |
| [Verifier and portable decoder](../RegScript/RV/Verifier/Code.lean) with [memory routines](Libc/Words.lean) | `loadLinked` | 1 | 12,113 |

For the verifier and decoder, [check.py](check.py) generates a proof
per block of up to 128 words. Lean requires their concatenation to
cover all of `Verifier.text` starting at word zero. Each block uses
its offset in that text, so a branch keeps its original target even
across a block boundary.
[`verifier_image`](VerifierFetch.lean) proves that any successful lookup
with the CPU ready at the corresponding PC gives the original four bytes
and the matching Sail encoder and decoder results. This theorem concerns
instruction fetch. It says nothing about the result of executing a
handler or about the contents of the separate read-only data section.

Each helper theorem applies [our loader](../RegScript/RV64.lean) to the committed
byte list. Lean inspects the five image modules and requires the
corresponding theorem type for each named byte list. A handwritten
function, `toSail`, translates each resulting instruction to a Sail
constructor using only its decoded fields and its word index. It checks
that registers, immediates and shifts fit. For PC-relative branches and
jumps it reconstructs a signed byte displacement and verifies that adding
it back gives the decoded target.

Sail's full [generated encoder](https://github.com/opencompl/sail-riscv-lean/blob/11d8fa212a60c05dcc9fe5db925dd4d06dad65b5/LeanRV64D/PlatformConfig.lean#L6840)
must then return the original 32-bit word. For MUL, MULHU, DIVU and DIVUW this holds for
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
takes the [initial segment through DIVW](https://github.com/opencompl/sail-riscv-lean/blob/11d8fa212a60c05dcc9fe5db925dd4d06dad65b5/LeanRV64D/InstsEnd.lean#L278-L2508)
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
| Register arithmetic | ADD SUB AND OR XOR SLT SLTU SLL SRL |
| Word arithmetic | ADDW SUBW SLLW SRLW |
| Immediate arithmetic | ADDI ANDI ORI XORI SLTI SLTIU ADDIW SLLIW SRLIW SLLI SRLI SRAI LUI |
| Multiply and divide | MUL MULHU DIVU DIVUW |
| Conditional branches | BEQ BNE BLT BGE BLTU BGEU |
| PC-relative arithmetic and jumps | AUIPC JAL JALR |

Branch proofs compare the condition and the taken byte address. AUIPC uses
the byte PC and a sign-extended upper immediate. JAL and JALR keep Sail's
next-PC lookup and jump handling. JALR reads the old source register and
clears bit zero of the computed target. Both jumps write the link register
only after a successful jump. Separate lemmas check loaded data extension
and the bit slices for stores.

## How do data bytes correspond?

[Memory.lean](Execution/Memory.lean) compares Sail's sequential
`PreSail.readBytes` and `PreSail.writeBytes` with [little-endian
RAM](../RegScript/RVRam.lean) for arbitrary widths. `Covers` requires
the finite Sail byte map to agree with RAM at every address in a
caller-specified domain. A read requires its entire interval to be in
that domain. A write preserves agreement with the updated RAM and
leaves all registers unchanged. The proof checks the order of the
runtime's actual list of byte stores.

[Access.lean](Execution/Access.lean) runs the pinned LOAD and STORE
handlers on [a flat memory interface](Execution/Flat.lean). The interface
reads the base register, adds the sign-extended displacement with 64-bit
wraparound and calls the runtime byte operations above. The proofs check
the resulting register and RAM state, including load extension and store
truncation. The region must cover every byte read. They model single-hart
RAM with no device accesses, page translation, permission checks or
alignment traps.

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

[Leaves.lean](Execution/Leaves.lean) checks **eight images with 108 words**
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
| `declaredPathWork` | 15 | |
| `declaredChainWork` | 26 | |
| `smaller` | 3 | BLTU |
| `floorLog2` | 37 | BGEU |

[`units_returns`](Execution/Leaves.lean) discharges the trace and
instruction obligations for the four words of `units`. For positive
`width` and `n + width < 2^64`, it proves a0 equals the
[restricted C expression](../RegScript/ChargePrograms.lean)
`(n + width - 1) / width`. It reuses the same
[`call_units`](../RegScript/RV/Charge/Units.lean) as the release audit.

## What does linked execution prove?

[`verifier_runs`](VerifierFetch.lean) starts at any PC in the verifier
and decoder text. Assume the [linked model](../RegScript/RVLinked.lean)
reaches a target outside `Verifier.text` within a given instruction
budget. The initial CPU must be ready at that PC. The Sail map must
cover the chosen RAM region and every read along the actual path
must lie inside it. Under these conditions the Sail run reaches the
same target with all 31 writable registers and the final bytes in
that region in agreement.

[The instruction proof](Link/Instructions.lean) handles every successful
translation, including indirect jumps that overwrite their own source.
[The simulation](Link/Simulate.lean) uses induction on the instruction
budget. Each retired step either continues from the matching PC,
registers and RAM or completes a transfer outside `Verifier.text`.
For example, reaching `memset` ends this segment. The [memory call
proof](#how-does-a-memory-call-run) then continues the execution on
`Libc.linked`. The simulation theorem transfers
a model result and does not by itself prove termination, the correctness
of the result or that the caller supplied every required byte.

[`verifier_reject`](VerifierEntry.lean) supplies those premises for
the initial argument failures at `rs_verify`. Given valid pointer bounds
and the ABI return address, the initialized receipt and workspace RAM
determine which inputs fail. Only paths that read the authentication
pointer require its eight bytes in the map. Within 24 instructions the
CPU returns false with the original nonvolatile registers, caller PC
and prescribed final memory on the covered region.

[The pooled entry](VerifierPooled.lean) handles a missing balance
pointer in at most 21 instructions and initial argument rejection
in at most 58. The separate `pooled_commit` theorem starts after the
internal call and assumes a Boolean result and the saved caller state.
It checks the receipt and budget updates through return.

[Control validation](VerifierControl.lean) starts after the optional
annex. The CPU tests the length before loading the header. Only a
`0xdb` header followed by at most 128 whole 32-byte nodes continues.
The [Lake comparison](../CheckSailImage.lean) matches this decision to
the imported C guard for every control buffer. In at most 16 steps the
CPU either reaches the next check or returns false through the saved
frame. Neither path writes memory or reads program bytes.

### How does a memory call run?

The caller proofs check the arguments and link at each call. They
continue for **every** return that meets the [memory and register
contract](Link/Memory.lean). This lets the [execution proof](Libc/Execute.lean)
use the exact CPU returned by the library, including changes to
caller-saved registers. For example, the comparison loop advances
its input pointers and decrements the count on each matching byte.

| Entry | Proof | Result on mapped, bounded spans |
| --- | --- | --- |
| `memcpy` at `0x40000` | [Copy](Libc/Move.lean) | Copy bytes from the source into a disjoint destination. |
| `memset` at `0x40004` | [Fill](Libc/Fill.lean) | Write the low byte of the value throughout the destination. |
| `memmove` at `0x40008` | [Move](Libc/Move.lean) | Copy the original source bytes even when the ranges overlap. |
| `memcmp` at `0x4000c` | [Compare](Libc/Compare.lean) | Preserve RAM and return zero or the signed difference of the first unequal pair of unsigned bytes. |

The two copy entries share one loop in each direction. When the
destination starts below the source, copying forward leaves all
unread bytes intact. Otherwise the code starts at the high end.
All three writers return the original destination. Zero length
requires no byte accesses. The verifier calls `memcmp` only on
nonempty spans, although [`compare_bytes`](Libc/Compare.lean) also
covers the empty case.

The loop proofs compose [instruction paths](Libc/Code.lean) by
induction on the remaining length. [`Path.execute`](Libc/Run.lean)
turns each complete path into a Sail run through the return. The
[fetch proof](Libc/Fetch.lean) lifts existing runs over `Verifier.text`
to `Libc.linked` so the caller, library and continuation can form
one run. Only the RV64 proof target links these routines. Native
builds use the platform library, and the separate helper images
retain their own contracts for memory calls.

### What does standalone verification prove?

[`Standalone.execute`](../CheckSailStandalone.lean) starts at word zero
of the release link, the entry to `rs_verify`. It constructs a
[linked execution](InputExecution.lean) back to the caller with the
nonvolatile registers preserved. The verdict and all five words of an
optional receipt agree with `Extensions.run` under the standalone
budget and with the [active physical body](../RegScript/CSource/Public/Active.lean)
in the imported C entry. A rejected call leaves a supplied receipt
zeroed.

The witness contains a stream, the program, a control block and an
optional annex. Standalone verification uses the program length on the
wire and takes no caller balance. It checks the witness sizes, annex
and control block before authentication. On approval the [single-input
reservation](InputReserveRun.lean) uses the declared units, including
an explicit zero. An absent declaration defaults to 164 plus the
[serialized witness size](InputWitnessRun.lean) in bytes. Malformed
headers and amounts above 4,000,000 units fail. Each unit buys four
ticks. The [entry debit](InputReserveAuthenticated.lean) must fit
before the [shared verifier](../CheckSailRelease.lean) can run.

The theorem covers arbitrary program bytes under `Standalone.ABI` at
520-byte register width. This requires a mapped witness array with
three or four descriptors and the specified stack, workspace and
buffer separation. The [resident layout](InputDebitLayout.lean)
requires a mapped null page tracker for admissible inputs.
The host supplies authentication and service replies. The execution
assumes successful finalization and fresh
storage if allocation is reached. The source comparison likewise
assumes an available workspace.

### How does the pooled verifier return?

[`pooled_after_deque`](../CheckSailRelease.lean) starts at the return
from the deque interpreter. [`verify_input`](InputFinish.lean)
calls [`rs_workspace_finish`](InputWorkspaceRun.lean), combines its
status with the deque verdict, and copies the receipt on success.
The [copy](InputCopyRun.lean) stores the hash block count first,
then reloads four signed words and stores their low 32 bits. The
[pooled wrapper](InputPublic.lean) consumes the balance on failure
and publishes the remaining balance on success even if the public
receipt pointer is null. The two returns add at most 39 and 23
instructions respectively.

This path assumes a [resident workspace](InputWorkspace.lean) with
no external provider. It requires both [caller frames](InputPooled.lean)
at the deque return, including the saved registers and output pointer.
The [source comparison](#how-far-does-execution-agree-with-the-release-interpreter)
derives those conditions for both verdicts on the supported paths.

[The four reader embeddings](VerifierLeaf.lean) check the actual
instruction locations in this link. They let the reader proofs above
run with the verifier's own branch targets. They do not assume that
a matching function name implies a matching implementation.

### Which pooled checks precede the deque?

[`pooled_public`](../CheckSailRelease.lean) starts at the first linked
instruction of `rs_verify_pooled` (word 5). It takes the [caller
bounds](InputWitnessEntry.lean), a [witness array](InputWitness.lean)
of three or four C spans, a balance and an optional receipt. Nonempty
items need nonnull pointers. Admissible inputs also need the
[resident layout](InputDebitLayout.lean), including the decoded program
bytes, linked read-only data and a null page tracker, and a
[backed witness stream](InputStreamSetup.lean).
The end of the stream must fit in 64 bits. Nonempty streams must avoid
the stack, workspace, balance, receipt and any allocated bank storage.

* [Entry](InputPrefixPooled.lean) clears the optional receipt, passes a
  temporary receipt to `verify_input` and resets the workspace error.
  [Oversized stream, decoded program and transmitted program lengths](InputPrefixReject.lean)
  can return before the shared verifier saves its registers.
* [The witness loop](InputWitnessRun.lean) checks the 4,000,000-byte
  limit using the item count, each CompactSize prefix and each payload.
  The program contributes its transmitted length to this total.
  The [selected spans](InputWitnessSelect.lean) use its decoded length.
  A fourth span must be nonempty and start with `0x50`.
* At word offset 105 in `verify_input`, `pooled_control` and `pooled_invalid`
  consume those results. A bad control length, undeclared tag, high
  balance or excessive expansion returns false without a host call.
* For admissible inputs, the [control checks](InputAuthLeaf.lean)
  read the `0xdb` tag and the [gate](InputAuthGate.lean) checks the
  16,000,000 tick cap and 16-fold expansion bound. The [indirect
  call](InputAuthRun.lean) delivers the verifier context and all three
  spans. The bytes at those addresses agree with the release input.
* The [callback contract](InputCallback.lean) allows either Boolean
  reply. It requires the ABI and all mapped bytes to survive. A false
  reply returns immediately. On true, [initialization](InputSetupRun.lean)
  calls `memset` and fills in the machine and stream.
* The [program debit](InputDebitRun.lean) compares `ceil(bytes / 8)`
  with the unsigned balance. Equality funds the program with zero
  ticks left. On a shortfall the verifier runs workspace cleanup
  and returns false. Otherwise it stores both work words and calls
  the deque with the decoded pointer and byte count.
* [`pooled_program`](../CheckSailRelease.lean) compares these outcomes
  with `PooledEntry.verifyInput`. A [direct scan return](WalkExecEarlyResult.lean)
  needs no main execution proof. This covers rejection and early SUCCESS,
  which pays the directory fee and skips the stream exhaustion check.
  A main with zero ticks after the directory fee either tests stream
  exhaustion if empty or [fails its first dispatch](WalkExecSpent.lean).
  [`SupportedMain.ofServices`](../CheckSailRelease.lean) supplies
  funded execution for any program on the release workspace with
  callbacks. [`programBytes.sound`](WalkExecProgramBytes.lean)
  supplies an alternative for supported byte sequences without callbacks.

[`PooledPublic.execute`](../CheckSailRelease.lean) exhibits a
[connected execution](InputExecution.lean) from that same CPU to the
caller for either authentication reply. Each segment runs in Sail to
the next host call or the final return. [`Input.Reply`](InputExecution.lean)
allows authentication, service callbacks, allocation and `free`. At
each of those calls the proof constructs a CPU with the specified
memory effects, ABI registers and return PC.
A reached allocation requires [fresh mapped storage](InputStorage.lean).
The witness chooses zero initial bytes for that storage and a `free`
that leaves RAM unchanged. It compares the return register, remaining
balance and optional receipt with `PooledEntry.pooled`. The original
`pooled_public` proof also quantifies over other permitted host replies,
including null allocation.

### What holds for an arbitrary serialized witness?

The [public proof](../CheckSailRelease.lean) has two entry points.

| Theorem | Decoder used for selection | Expected observation |
| --- | --- | --- |
| `scheduled_public` | [Executable wire decoder](../RegScript/ZstdTransport.lean) | [`Scheduled.active`](../RegScript/ScheduledActive.lean) |
| `scheduled_source` | Modeled C entry points with arbitrary initial slot bytes | [`CSource.Public.activeScheduled`](../RegScript/CSource/Public/Active.lean) |

A missing input or failed authentication gives the zero observation
on the host. On success `Transport.admitted` identifies the exact
transmitted item and control path, proves the original physical size
and reduces admission to the 16,000,000 tick cap. The verifier uses
the decoded program length for the entry charge and the transmitted
length for physical size. `ScheduledExecution` gives a connected Sail
run under `PooledABI` and the reached allocation contract. It matches
the return register, balance and all five words of a requested receipt.

The caller supplies the transaction and authenticated paths indexed
by input. The host supplies decoding and the authentication reply. For raw and
resident programs the reply allows execution. For P2 the
[host check](../RegScript/ExecutionActive.lean) replays the modeled
body with byte-level access checks. A failed body or access can give a
negative reply before the linked body executes. The separate
`pooled_public` theorem covers both replies. Native decoder execution
and this host replay are outside the linked execution in these theorems.

### Where does direct compact Zstd execution stop?

The [linked wrapper](ZstdEntry.lean) rejects requests above 128 KiB.
For a positive in-range request with nonnull work and output pointers,
the proof follows the 176-byte stack clear, both stack frames and the
[prefix reader](ZstdPrefix.lean). A [size mismatch](ZstdMismatch.lean)
returns false through both frames. A matching prefix implies a null
page tape and reaches [`compressed_block`](ZstdInvoke.lean).

[Block execution](ZstdBlockRun.lean) rejects truncated literal headers
for all four kinds. For raw and RLE literals it computes the decoded
count, bounds the payload and reads the sequence count. A nonzero
count reaches the sequence decoder. Zero requires a nonempty literal
section and no trailing bytes before calling `emit_literals`.
[One complete rejection proof](ZstdBlockDirect.lean) starts at
`z16_decode` with a matching size byte from 1 through 252 and any
one following byte. Even zero raw literals would still require a
sequence count. The CPU returns false to the caller.

The [resident emitter](ZstdEmitRun.lean) takes a null page tape and
a positive count that fits at the current position in 128 KiB. It
stores a single raw byte inline. Larger raw copies use `memcpy` with
disjoint spans, and repeated bytes use `memset`. The [RLE block](ZstdLiteralBlock.lean)
proof joins the emitter to the block return. The [post-block proof](ZstdAfterBlock.lean)
requires the ABI and live frame bytes to survive and checks the final
output position.

For a direct block with a single repeated byte and zero sequences,
[`zstdRepeatVerdict`](ZstdRepeatVerdict.lean) proves that the caller sees
success exactly when the payload fits the declared output size and
the run length equals that size. The payload takes the literal header
width plus two bytes. With a one-byte header, `[n, 8*n+1, b, 0]` succeeds
for `3 ≤ n ≤ 31`. The [wire proof](ZstdRepeatWire.lean) also covers
two- and three-byte headers, including wider encodings of short runs.
[`zstdRepeatDecode`](ZstdRepeatRun.lean) checks every output byte up to
128 KiB. The [entry conditions](ZstdRepeatPrefix.lean) require mapped
scratch and input and output buffers above the stack. The clear and
repeat fills use the `memset` contract.

A [raw literal block with zero sequences](ZstdRawRun.lean) always
returns false at this same decoder entry. Its header and sequence
count make the payload larger than the output. Raising the declared
size to pass the payload check leaves the final output position short.
The proof accounts for bytes copied before rejection and requires
disjoint spans for `memcpy`. This case concerns literals
inside a compressed block. It says nothing about raw program transport.

For raw and RLE literals with a nonzero sequence marker, the
[sequence header proof](ZstdSequenceRun.lean) follows the linked
block through its count and mode checks. A truncated count, a missing
mode byte, a zero count, more matches than the remaining space can
hold at three bytes each, or nonzero reserved mode bits return false.
[`zstdMalformedSequence`](ZstdSequenceDirect.lean) proves that return
from the decoder entry for the [corresponding wire bytes](ZstdSequenceWire.lean).
A valid header supplies the [arguments](ZstdSequenceModes.lean) of the
first literal-length table call.

[`zstdDirectSequenceHeader`](../CheckSailImage.lean) starts at the public
decoder entry for a direct block with a canonical size prefix, a complete
raw or repeated literal section and a nonzero first sequence-count byte.
The [remaining bytes](Zstd/Build/DirectInput.lean) are arbitrary. The proof
checks the payload bound, then compares the linked execution with
[`seqHeader`](../RegScript/ZstdSequences.lean) on the original sequence
bytes and a fresh history. It removes the proof fields from the three
tables and retains every row, the indices, count, remaining bits and
input slice.

Failure returns zero to the public caller. The [unwind proof](Zstd/Sequence/Failure.lean)
uses the preserved spill slots and live bytes in the two outer frames.
A rejected stream may already have changed the input cursor, table rows,
logs or `have_sequences` flag. Success reaches word 10550, the first
offset-symbol lookup in the sequence loop.

The [storage assumptions](Zstd/Sequence/Layout.lean) reserve 5,120 bytes
above the stack, separate from the input. The three tables use 2,048,
1,024 and 2,048 bytes respectively. The linked constants sit below
the stack. The block, reader and builder together require 1,168 mapped
bytes below the inner decoder frame. The narrower
[`zstdDirectLiteralLengths`](../CheckSailImage.lean) proof needs only the
first 2,048 bytes of table storage and stops at word 9758.

| Mode | What the proof checks for each alphabet |
| --- | --- |
| Predefined | [Load the signed frequencies](Zstd/Sequence/Predefined.lean) and build the default table without consuming a byte. |
| Single symbol | [Reject a missing or out-of-range symbol](Zstd/Sequence/Symbol.lean), or consume one byte and install one row. The alphabet sizes are 36, 32 and 53. |
| Compressed | [Read the distribution](Zstd/Sequence/Compressed.lean) and build the table with a maximum log of 9, 8 or 9. |
| Repeat | [Reject reuse](Zstd/Sequence/Symbol.lean) because the fresh decoder has no previous table. |

[All three calls](Zstd/Sequence/Tables.lean) advance the same cursor.
The [row proof](Zstd/Sequence/Rows.lean) shows why later writes cannot
overwrite earlier tables. The [marker check](Zstd/Sequence/Start.lean)
requires a nonzero last byte and enough bits below its high bit for all
three indices. The [reverse reader](Zstd/Sequence/Look.lean) loads at
most eight bytes from the live prefix. A marker-only stream can supply
three zero-width fields. The [initial state proof](Zstd/Sequence/Initial.lean)
checks the indices in literal-length, offset and match-length order
against the individual bit reads.

At loop entry, the [saved words](Zstd/Sequence/Stores.lean) identify
the three indices, table pointers, input and recent-offset pointer.
An [offset symbol above 17](Zstd/Sequence/OffsetReject.lean) returns
zero before another refill. Otherwise the [refill](Zstd/Sequence/Refill.lean)
takes at most 52 instructions. The [width guard](Zstd/Sequence/Widths.lean)
uses the [linked code lengths](Zstd/Sequence/LengthWidths.lean) to
check a request of at most 49 bits.

### What does the first command proof cover?

[`zstdDirectFirstCommand`](../CheckSailImage.lean) starts at the public
decoder entry under the same storage and literal assumptions. It takes
a payload that fits and a successful nonempty reference header. The
[first request](../RegScript/Zstd/Sequence/First.lean) derives the
three rows, length bases and field widths from that header.

| Case | Linked behavior |
| --- | --- |
| Offset symbol above 17, missing extra bits, too many literals or oversized match | [Return zero](Zstd/Sequence/Request.lean) before changing the sequence count. |
| Last sequence | [Skip all state reads](Zstd/Sequence/Next.lean) and retain the current indices. |
| Another sequence follows | [Check the remaining bits](Zstd/Sequence/Transition.lean), then update the literal, match and offset indices in that order. A short read returns zero. |
| New or repeated offset | [Update the three distances](Zstd/Sequence/Resolve.lean) using the original aligned word. |
| Zero distance or source beyond the pending literals | [Return zero](Zstd/Sequence/Distance.lean) before any output write. |
| Valid command with a reachable source | Reach word 10806 with the [command and saved state](Zstd/Sequence/CopyState.lean) ready for the first copy. |

The [transition window](Zstd/Sequence/TransitionWindow.lean) can reuse
the original 64-bit load when the extra fields and the next three
indices use at most 57 bits. Up to seven bits can lie above the
cursor. At 58 bits the code reloads at the new cursor. Both paths
read the same fields as the reference decoder.

For example, the initial history starts with distance one. The
decrement case selects zero, which `seqStep` rejects. The machine
stores that zero and rejects it at the next unsigned distance check.
The theorem compares the result without assuming that failed commands
roll back history. A positive distance can also fail the output check
after a successful `seqStep`.

[`zstdDirectFirstOutput`](../CheckSailImage.lean) continues through
the [literal copy](Zstd/Sequence/MatchStart.lean), the
[match](Zstd/Sequence/CopyMatch.lean) and the
[position update](Zstd/Sequence/Advanced.lean). A terminal command
goes through the [suffix](Zstd/Sequence/Suffix.lean) and the public
size check. Otherwise the next iteration starts at word 10550.

### What does the resident ABI proof cover?

[`zstdResidentABI`](../CheckSailImage.lean) follows the linked
`z16_decode` from word 9310 to its caller. It compares the return
flag with [`residentABI`](../RegScript/ZstdABI.lean) for arbitrary
input bytes, pointers and 64-bit capacities. On success it also
requires every output byte to agree. The proof checks preserved
registers on both outcomes. A failure can leave partial output.

The [entry guards](Zstd/Resident/Guard.lean) reject null arguments,
zero capacity and capacities over 131,072 bytes. These paths require
only the outer stack frames. For a call that passes those guards,
`ResidentMemory` supplies the stack, linked constants, input,
output and 9,216 bytes of workspace. The first 5,120 bytes hold the
sequence tables and the remaining 4,096 hold the Huffman table.
Buffers are above the stack and pairwise disjoint. The output end
pointer fits in 64 bits. The [memory call relation](Link/Memory.lean)
quantifies over all returns satisfying the register and byte contracts
for `memset` and disjoint `memcpy`. [`Libc.resident`](Libc/Paged.lean)
composes the corresponding library runs with the decoder.

The [prefix proof](Zstd/Resident/Prefix.lean) shows that passing
the comparison requires the canonical size field for the requested
capacity and a nonempty body no larger than that capacity. The
[other inputs](Zstd/Resident/Reject.lean) return false. After that
check, `zstdResidentBody` handles all four literal kinds. The
independent size query [`zstdSizeABI`](../CheckSailImage.lean)
starts at word 9201 and covers both resident and P2 prefixes.
It checks the stored result and the exact write footprint.

The [reference loop](../RegScript/Zstd/Sequence/Resident.lean)
interleaves parsing with copies. Its equivalence to the
[wire decoder](../RegScript/Zstd/Sequence/Wire.lean) lets the linked
proof follow the sequence count even when a command consumes no bits.
Each [iteration](Zstd/Sequence/Iterate.lean) starts with the current
FSE states, recent distances, literal cursor and bytes already written.
The initial bit count lives in a register. The first
[offset resolution](Zstd/Sequence/IterDistance.lean) writes the spill
before the decoder reloads it.

For example, with distance two a six-byte match starting after
`ab` appends `ababab`. The [byte proof](Zstd/Sequence/IterCopyBytes.lean)
uses the offset modulo the distance to read the corresponding
source byte from the earlier output or the pending literals.
[Advance](Zstd/Sequence/IterAdvance.lean) preserves those bytes and
deducts only the match length from the match budget. The final
[return](Zstd/Sequence/FinishTrailing.lean) rejects leftover bits
before emitting trailing literals, then checks the final size.

A resident block has no previous tree. The [frame stores](Zstd/Huffman/Frame.lean)
set the tree log to zero. A [reuse request](Zstd/Huffman/Direct.lean)
either fails a length check or loads that zero and returns failure.
The [header loads](Zstd/Huffman/HeaderLoad.lean) and
[size checks](Zstd/Huffman/Sizes.lean) also apply to a new tree.
For a new tree, `zstdResidentCoded` handles both
[packed weights](Zstd/Huffman/Nibbles.lean) and the
[FSE reader](Zstd/Huffman/FseRead.lean). It checks every installed
[lookup entry](Zstd/Huffman/Canonical.lean) against the wire symbol
and bit width. A [stream plan](../CheckSailImage.lean) relates the
one or four cursors to the corresponding payload slices. If the
first three quotas already supply all symbols, the final cursor
must have zero bits left.

The [cursor loop](../RegScript/Zstd/Sequence/Cursors.lean) gives the
same result as decoding the literals in advance. Each successful
request splits the full decode at the requested byte. The suffix
is exactly what the updated cursors will produce. If the full
decode fails, no partition of the requests can succeed. The
[linked traversal](Zstd/Huffman/QueueTraverse.lean) uses this split
in both the [standalone emitter](Zstd/Huffman/QueueRun.lean) and
the [inlined command loop](Zstd/Huffman/QueueInline.lean). Each
has its own checked PCs, register assignments and failure branch.

### What do the paged ABI proofs cover?

The two P2 calls share one decoder. On success, the visitor observes
bytes in logical order, even if the next page overwrites the same
physical slot. The planner observes which pages are needed to decode
later pages. Both calls reject malformed input.

| Entry in the [release link](ReleaseImage.lean) | [Theorem](../CheckSailImage.lean) | What success establishes |
| --- | --- | --- |
| `z16_size` at word 9201 | `zstdSizeABI` | The size field and the exact write footprint |
| `z16_decode` at word 9310 | `zstdResidentABI` | Every byte of the resident output |
| `z16_decode_p2` at word 9490 | `zstdPagedABI` | The enabled visitor's complete page sequence and all 131,072 final buffer bytes |
| `z16_plan` at word 9540 | `zstdPlanABI` | The little-endian 16-bit last-use entry for every logical page |

Each proof starts with the CPU ready at the entry word and checks
the return to the caller, including the status and preserved registers.
Size, resident decode and planning each have one continuous
Sail run on `Libc.linked`. [`PageRuns`](Libc/Paged.lean) allows only
visitor calls to interrupt P2 decode. `PageRuns.disabled` gives one
continuous run for a null visitor, including on malformed inputs.

The [reference ABI](../RegScript/ZstdABI.lean) takes the decoder body
after the caller has selected the format. Size checks the prefix.
A valid prefix can still precede a malformed payload. The P2 capacity
must be between 131,073 and 4,000,000 bytes, inclusive. No hypothesis
requires a valid compressed stream.

#### How does the loop handle a page that has been reused?

Number pages from zero. Consider a match on page 65 that reads
from page 63. If page 64 already replaced page 63 in its slot,
the old bytes are unavailable.
The [match proof](Zstd/Paged/ReplayCall.lean) checks the source owner
before reading it. A stale owner means rejection even when the slot
happens to hold the expected byte. When a match stays entirely
within the current page, the [inline path](Zstd/Paged/FastRun.lean)
can use the installed page directly. The [route proof](Zstd/Paged/Route.lean)
checks both paths against the same wire copy.

The [outer loop](Zstd/Paged/DecodeWireLoop.lean) tracks the input cursor,
literal tree, sequence tables, recent offsets and physical output history
between blocks. For each [compressed block](Zstd/Paged/HeaderExecute.lean),
the [command induction](Zstd/Paged/Loop.lean) follows the remaining
sequence count. A [request](Zstd/Paged/PendingSplit.lean) splits the
pending literals into the bytes needed before the match and the
remaining cursors. The [final drain](Zstd/Paged/Drain.lean) still has
to check every stream end. Together these prove the
[wire result](Zstd/Paged/Wire.lean), including the sequence trace.
`Paged.compressedBlocks` supplies this execution proof to both
[public wrappers](Zstd/Paged/ABI.lean).

The [visitor relation](Zstd/Paged/Visits.lean) takes a snapshot at
each call. On success these are consecutive 2,048-byte slices, with
the final slice shortened to the actual remaining length. A null
visitor gives an empty transcript. [Physical replay](../RegScript/ZstdPhysical.lean)
starts with the original contents of every slot, so unwritten
bytes are checked too. The planner calls no visitor. Its
[last-use fold](../RegScript/ZstdPlan.lean) starts each page at
its own index and includes decoder reads. The VM's later program
reads impose [separate scheduling requirements](../RegScript/Scheduled.lean).

#### What must the caller and host provide?

* [Memory](Zstd/Paged/ABIEntry.lean) states which stack and argument
  ranges must exist after each guard. For an admitted prefix,
  [storage](Zstd/Paged/ABIState.lean) includes a 9,216-byte workspace,
  a 128 KiB slot buffer, the linked constants and the nested stack
  frames. The input, workspace, output and any planner table occupy
  disjoint spans. The planner needs space for two bytes per page.
* A nonnull visitor must have a representable address beyond the
  linked image, at least `0x400b4`. It must return to the supplied
  address and restore the ABI registers and
  **every byte in the mapped domain**, including any mapped stack
  scratch below its stack pointer. Private visitor state can live
  outside this domain. The host remains responsible for the visitor's
  behavior and termination.
* A failed decode can leave writes and provisional deliveries.
  Discard them. The proof checks the failure return without promising
  rollback or a particular failure transcript. The caller still
  checks witness expansion limits and authentication.

### What does the linked FSE proof cover?

[`read_fse_agrees`](../CheckSailImage.lean) compares three executions
for the same input. The wire parser gives the expected result, the
interpreter runs the recovered C declaration, and Sail executes the
release instructions starting at word 11770. Both outcomes return to
the caller. Failure returns zero and leaves the input cursor unchanged.
The log may already have been written. Success returns one, commits
the cursor and log, and puts the expected base, symbol and bit count
in every four-byte table entry.

The proof assumes a backed input, a maximum log at most 9, at most
53 symbols, and separate storage for the input, cursor, log, table
and stack. The [storage conditions](Zstd/Build/Return.lean) reserve
208 bytes for the reader and 112 for the builder. At the [106-byte
zero fill](ZstdFseInit.lean) the proof continues from every return
that implements the fill and preserves the required ABI registers.
The public decoder proofs execute the [linked `memset`](Libc/Fill.lean)
to supply that return. All four log bytes must be mapped so that
the guarantee includes the published log.

1. The [field reader](ZstdFseField.lean) computes the width and
   preflights the entire refill. If two bytes are needed and only one
   is left, the linked code rejects before loading it. The C model
   can consume that byte in its local header. Neither publishes a
   changed cursor on failure.
2. The [distribution loop](ZstdFseDistribution.lean) makes progress
   even when the frequency is zero. Each successful iteration advances
   the symbol count. The [wire comparison](ZstdFseWireDistribution.lean)
   checks the exact fields and skips. The [failure proof](ZstdFseWireReject.lean)
   accounts for the machine checking the alphabet after each skip
   while the wire parser checks the accumulated run.
3. The [table builder](Zstd/Build/Run.lean) starts at word 11963.
   It puts rare symbols at the back, scatters positive symbols
   across the remaining slots and fills the transition entries.
   The [placement proof](Zstd/Build/Placed.lean) removes any
   dependence on the initial table bytes.
4. [`first_fse_agrees`](../CheckSailImage.lean) applies the result to
   the first compressed literal-length table. Its [caller proof](Zstd/Build/First.lean)
   uses the original input after the mode byte and preserves the
   mode byte for the next table.
5. The [readback proof](Zstd/Build/Observe.lean) uses `PreSail.readBytes`
   at the return PC to check the log and table, plus the cursor for
   the compressed case. [`TableAt.transition`](../CheckSailImage.lean)
   shows that for a valid table, each stored symbol is in range and
   every suffix of the stored width leads to another initialized row.

## How much of the full opcode replay is linked?

The [public comparison](../CheckSailRelease.lean) covers arbitrary
decoded programs on the [release image](ReleaseImage.lean) given
the memory layout and host contracts, a service table and 520-byte registers.
`SupportedMain.ofServices` requires no program classifier, routine
summaries or examples. A [separate classifier](WalkExecProgramBytes.lean)
can prove support for some programs without that table.
Both routes use the [same stack layout](WalkExecStackBounds.lean).
The full layout reserves 27,648 bytes below the input frame. This
includes the 22,576-byte deque frame and 5,072 bytes of execution
scratch. The deepest path budgets 112 bytes for the walker, 3,904 for
`rs_extension`, 272 for TAPBRANCH, 288 for SHA256 resume, 432 for
the update loop and 64 more for nested writes. The public contract
places the bottom of this stack at or above `0x1cbb0` to protect
the linked SHA constants.

The [release proof](WalkExecAllRelease.lean) links each opcode to
the same [dispatch code](VerifierReplay.lean). The [policy call sites](VerifierExecPolicy.lean)
show how the [grouped ALU](WalkAluPolicy.lean) passes a [local reader](WalkAluDescriptor.lean)
over two decoded selectors. The [kind table](WalkAluPolicyCode.lean)
selects the policy operation. [Scalar JOIN](WalkExecAllJoinScalar.lean)
passes the program reader directly to the copy kernel. Both call
`rs_policy_op` with the destination in `a3`.

[Range induction](WalkExecAllRange.lean) splits a successful scan at
each frame. It carries the current release state, actual Sail CPU,
[receipt and saved ranges](WalkExecAllState.lean). Each handler must
reach the next cursor or return through failure cleanup. A handler
never has to prove the rest of the program. The scan supplies depth
bounds and both branch extents. The [IF selection](WalkExecAllBranch.lean),
[one-time loop charge](WalkExecAllLoop.lean) and [three return rules](WalkExecAllReturn.lean)
use the linked walker. The [dispatch debit](WalkExecAllDispatch.lean)
handles exhaustion before any funded handler proof is needed.

[Operand packing](../RegScript/Extensions/Packing.lean) separates wire
length from execution checks. The [family D switch](WalkUnaryRoute.lean)
peeks at the selector before it chooses a handler. The
[SIGHASH path](WalkExecAllSighashFlag.lean) leaves it for the base
reader. The other paths consume it in the walker. The physical cursor
therefore advances once in either case. A reserved string ID signals
SUCCESS during scanning. An invalid SIGHASH flag rejects only if
execution reaches it.

The ten binary ALU operations share [one three-byte encoding](../../register-script.md).
The [linked table check](VerifierAluTable.lean) compares all 996 assigned
halfwords with the [generated table](../RegScript/AluTable.lean). On
execution the [group lookup](WalkAluFetch.lean) recovers the operation
and both selector groups. The [Boolean guard](WalkAluCheck.lean)
checks the two selectors before the [ordinal remap](WalkAluTags.lean).
The [temporary reader](WalkAluDescriptor.lean) holds two decoded
selectors in the 80-byte helper frame. The [return proof](WalkExecAllAluReturn.lean)
restores the enclosing walker with its program cursor past the two
physical fields. The internal policy ID occupies no program byte.
[The reader proof](WalkExecAllAluReader.lean) tracks the physical
cursor and the temporary reader separately. [The execution proof](WalkExecAllAlu.lean)
handles missing operands, result writes and the return to the walker
using the [decoded operation and destination](WalkExecAllAluModel.lean).

| Instruction | Linked result |
| --- | --- |
| VERIFY | [Complete local execution](WalkExecAllFlags.lean), including failed reads and short budgets. |
| Scalar JOIN | [Resolve one selector](PolicyDataRead.lean), then [load its pointer and length](PolicyDataCharge.lean) without a second debit. |
| Destination 15 | [Bank-zero push](WalkExecAllPushRun.lean), including a full queue, width mismatch and reads from the queue being extended. |
| Base operations | The [eight routes](WalkExecAllBaseBodies.lean) and [extension dispatch](WalkExecAllExtensionBody.lean) supply the handler bodies to the active walker. |
| Constants | [Inline literals](WalkExecAllLiteralBody.lean), [seven string IDs](WalkExecAllStringBody.lean) and [seven SHA256 starting states](WalkExecAllInitialState.lean) use the cell writer. |
| TXGET | [Select direct or indexed fields](WalkExecAllTxGetBody.lean), handle unavailable data and check the length and destination. Dispatch covers the read. |
| LOADPATH | [Replace the bank](WalkExecAllLoadPathBody.lean) with authenticated siblings. Require fixed 32-byte cells and capacity for at least 128 entries, including for an empty path. |
| TRIM | [Drop a prefix and suffix or clear the bank](WalkExecAllTrimBody.lean). Two zero counts preserve the live range. ALL uses a distinct encoding. |
| NOT | [Read and invert](WalkExecAllNot.lean) for every selector and destination. A missing operand or insufficient work fails. The retired wire selector `0a` after a `b0–bf` header signals SUCCESS. |
| SIZE | [Write the length](WalkExecAllSize.lean) to any destination. The escaped selector `ef 0f` reads the decoded program length. Other selectors must resolve an operand. Neither path charges for its bytes. |
| EQUAL | [Compare both spans](ExecPolicyPairEqualFinish.lean) after charging for the longer one. Different lengths and two empty inputs skip the `memcmp` call. |
| BOOLAND, BOOLOR | [Resolve both selectors](WalkExecAllPairRead.lean) before the [short-circuit scans](ExecPolicyPairShort.lean). A missing second operand fails even if the first determines the result. |
| XOR, AND, OR | [Pad the shorter input with zeros](ExecPolicyByteBinary.lean) and write exactly the longer length. Dispatch covers the common prefix and the suffix. |
| INVERT, BYTEREV | [Read one selector](ExecPolicyByteOperands.lean) and [write the full result](ExecPolicyByteUnary.lean), including the empty value. |
| ADD, SUB, NUMEQUAL, LT | [Read two numbers](ExecPolicyArithOperands.lean), check widths, then [write the eight-byte result](WalkExecAllArith.lean) to any destination. The header covers the charge. |
| MUL, MULADD | [Verify both product words](ExecProductCompute.lean) and [the ordered writes](WalkExecAllProductWrite.lean), including an aliased register, two pushes or a failed second push. |
| SLICE and PROGRAM | [Both entry points](WalkExecAllSliceBodies.lean) cover all short and extended forms. Program reads use the decoded leaf. Scalar reads include zero padding and fields that cross a byte boundary. |
| SHA256STREAM | [Decode and charge the vector](WalkExecAllShaBody.lean), then [request a digest](WalkExecAllShaDigest.lean) or [resume hashing](WalkExecAllShaResume.lean). Finalization writes the requested digest prefix. Update writes an encoded state. |
| SIGHASH | [Charge 25 ticks, resolve the flag and select the code position](WalkExecAllSighashBody.lean). A hit uses the existing digest. On a miss, [publish the cache bit](WalkExecAllSighashFetch.lean) only after a successful 32-byte reply. |
| PATH | [Read the node and siblings](WalkExecAllPathRead.lean), [price the path](WalkExecAllPathPay.lean) and [run the traversal](WalkExecAllPathBody.lean). The result can be the original node, the hashed leaf, or the last parent. |
| PATH TAPBRANCH | [Order the children](ExecTapSort.lean) and [hash each pair](ExecTapHash.lean) from the [linked tagged state](VerifierExecTapConstants.lean). Consume the requested oldest siblings from a fixed 32-byte bank. |
| CHAIN | Resolve a [seed or witness draw](WalkExecAllChainSeed.lean) and a [start or ordinal-indexed byte](WalkExecAllChainDigit.lean) before the prefix. [Charge and run the interval](WalkExecAllChainBody.lean), including the zero-round case. |
| JOIN | [Expand selectors](WalkExecAllSegmentDecode.lean) and [write the concatenation](WalkExecAllJoinBody.lean) with optional length prefixes. The result must fit 520 bytes. |
| JOIN_BITS | [Combine two unsigned words](WalkExecAllJoinBits.lean) with a shift from 0 to 64. Reject oversized inputs, overlapping bits or a value that cannot fit the requested width. |
| DIGITS | [Decode and extract](WalkExecAllDigitsBody.lean) 1 to 64 fields of 1 to 8 bits. Each result occupies one byte. The charge is the number of fields. |
| REDUCE | [Run all six modes](WalkExecAllReduction.lean) with a pivot byte or a second vector. Reject unequal lengths or a result too large for the requested width. |
| READ | [Consume a witness prefix](WalkExecAllRead.lean) and write it to a register or bank. A zero or unavailable length fails before the cursor moves. |
| ARG | [Read a CompactSize length and borrow the payload](WalkExecAllArg.lean). Accept an empty value. Reject a length above 520, insufficient work or missing bytes. |
| LOAD32 | [Debit and consume four little-endian bytes](WalkExecAllLoad32.lean). Write the zero-extended value as an eight-byte little-endian word. |
| LOADCOMPACT | [Decode a canonical CompactSize](WalkExecAllLoadCompact.lean) and charge one tick through `0xffffffff`, two above it. Write the same word format as LOAD32. |
| PACKCOMPACT | [Encode an eight-byte word](WalkExecAllPackCompact.lean) as a canonical CompactSize, including the nine-byte form. |
| PACK | [Convert a word](WalkExecAllPackCompactWord.lean) to a script number or a minimal unsigned magnitude in either byte order. |
| UNPACK | [Convert back to a word](WalkExecAllUnpack.lean). Unsigned inputs may have padding up to eight bytes. Signed inputs must be canonical. |
| VERIFY_EQUAL | [Read the header register and tagged operand](WalkExecAllVerifyEqual.lean), charge for the longer value and reject a mismatch. The right side may be a selector or a literal. |
| LOADCURVE | [Service step](WalkExecAllCurve.lean) for the effect header `0x55`. A named ID installs width 32 or 66 and clears the descriptor. An explicit domain checks the fields, charges, calls out and retains the program span on success. |
| BIP340SCHNORRVERIFY | [Service step](WalkExecAllSchnorr.lean) through operand reads, length checks, pricing, the host call and the expectation check. A failed call rejects. A completed negative verdict matches literal `e` or a zero word. |
| ABS_HEIGHT, ABS_TIME, REL_BLOCKS, REL_TIME512 | [Read the selector and check the time bound](WalkExecAllTimelock.lean). The [amount decoder](ExecPolicyTimelockAmount.lean) accepts only minimal, nonnegative Script numbers of at most five bytes. The [mode check](ExecPolicyTimelockCheck.lean) uses the original transaction fields. |
| BREAD, BWRITE | [Resolve the age](WalkExecAllBankIndexed.lean) and check it against the live count. [Read into a register](WalkExecAllBankRead.lean) or [replace a live entry](WalkExecAllBankEdit.lean). |
| WRITE, PUSH, PUSHFRONT | [Append](WalkExecAllBankPush.lean) or [insert at the front](WalkExecAllBankEdit.lean). Only WRITE evicts the oldest entry when full. |
| POP, POPFRONT, COUNT | [Remove the newest or oldest entry](WalkExecAllBankPop.lean), rejecting on an empty deque, or [write the count](WalkExecAllBankCount.lean). |
| Direct, RESTORE and BATCH | [Decode all records](WalkExecAllRecords.lean) and [select the first target](WalkExecAllCall.lean). [Load all arguments](WalkExecAllArgBankLoop.lean), check admission and [resume the caller](WalkExecAllCallBody.lean). [Depth induction](WalkExecAllRoutineSteps.lean) covers the bodies, including nested calls. |

[The service steps](WalkExecAllServiceRelease.lean) use the linked
release image and the same host as `releaseServiceSteps` in the
[public comparison](../CheckSailRelease.lean). [Setup](InputServiceFields.lean)
establishes the default named curve, empty digest cache and service table pointer. At every
[instruction boundary](WalkExecAllState.lean), the physical curve must
match the release state. Explicit descriptors stay outside the stack,
machine, writable cells and both kinds of bank storage. LOADCURVE
establishes this invariant for its new curve. The other linked handlers
preserve it, including across register writes and bank pushes.

The [88-byte verifier table](InputServiceTable.lean) contains the
caller context, transaction version, lock time and sequence, the
authentication and cryptographic entry points, a null page tracker
at byte 72 and the transaction callback at byte 80. The linked proof
requires successful SHA256 results to agree with `Hash.sha256`.
The optional CHAIN accelerator can be null. Authentication and
installed services [start past both code regions](Libc/Fetch.lean)
at `0x400b4` or higher. Service replay requires an eight-byte aligned
stack. In the [PATH loop](ExecHashPathLevel.lean) the compiler uses
OR to add a byte offset from 0 to 7 to an aligned pointer.
The [digest contract](Link/Digest.lean) requires a separate 32-byte
output buffer and readable spans in descriptor order.

The [TXGET decoder](WalkExecAllTxGetEntry.lean) extracts the low
nibble of the selector. It uses the [extension frame](ExecExtensionTxGetFrame.lean)
for the callback result and the optional index.
The [transaction call](Link/Transaction.lean) passes the user pointer,
field, index and address of a 16-byte result descriptor. For an
available field it returns a pointer and length. A missing value
returns failure. Direct TXGET fields use index zero. Indexed fields
use the decoded unsigned word. Fields `0x0d` and `0x0e` expose
the host's cached spending total and fee. The model defines both
from the [same transaction](../RegScript/Extensions/TxGet.lean).
The private host selector `0x100` supplies `LOADPATH` with the
concatenated siblings in leaf-to-root order. The four-bit `TXGET`
field cannot request that path.
[ServiceInput](InputServiceInput.lean) requires a borrowed span for
every available value. The caller supplies its address in
`ServicePCs.valueAt`. The [preservation proof](WalkExecAllTransactionData.lean)
keeps the bytes readable across setup and execution. A fresh bank
allocation must avoid these spans, the witness stream and the table.
The host resolves the requested index against the transaction and
authenticated paths. The verifier checks the returned length before
writing. Each TXGET costs one tick. LOADPATH pays the dispatch tick
and four ticks for each sibling.

The [PATH decoder](ExecHashPathPacked.lean) expands the packed
index and node selectors before either source is resolved. The long
form is rejected when the pair fits in one byte. PATH reads the
sibling vector once. The [stream lemma](ExecHashPathLevels.lean)
relates that read to consuming one sibling at each level, preserving
any suffix. The [loop induction](ExecHashPathRun.lean) uses the low
index bit to order the children, then shifts the index and writes
the next height and address. A successful digest replaces the
current node. If both the leaf hash and the levels are skipped,
the [writer](WalkExecAllPathFinish.lean) can use the original borrowed
node directly.

The [SIGHASH cache](WalkExecAllSighashCache.lean) occupies bytes
88 through 316 of the machine. It holds a code position, a mask
and seven 32-byte slots. Literal selectors `08–0f` and register
selectors `20–2f` request the [instruction offset](WalkExecAllSighashPosition.lean)
within the full decoded program. The reader has already advanced by
two bytes, so the code subtracts two to recover the header position.
Selectors `00–07` and `10–1f` use position `0xffffffff`. The
[flag decoder](WalkExecAllSighashFlag.lean) rejects `04`, `0c`, `1f`
and `2f` on execution. A change of position clears the mask. An
invalid flag or an unfunded request fails before
the host call at table offset 32.

CHAIN reads the optional callback at byte 48. With a null pointer
the [linked loop](ExecHashRoundsRun.lean) calls the digest at byte 40
for each round. Its proof uses induction over the remaining interval.
The first input borrows the seed. Each later input borrows the
truncated result of the last round. Since the stop value fits in a
byte, [the other counter bytes stay zero](ExecHashRoundsCounter.lean).
A failed digest exits before copying or counting the result.
With an accelerator, [the host contract](Link/ServiceCall.lean)
requires the same result as the whole interval. The proof checks
the arguments and destination, including the ninth argument on the
stack. It assumes the accelerator implements this contract.

[Range replay](WalkExecAllRange.lean)
uses the same host across branches, repeated visits and ordinary
instructions. Each call recovers the [installed slots](WalkExecAllServiceInitial.lean)
and current curve. [Pooled execution](../CheckSailRelease.lean) connects
these steps to the public return, including calls from routines.
Programs covered by the byte checker can use the memory-only route
without supplying callbacks.

[READ](ExecReadStream.lean) uses a second cursor for the witness stream.
The [replay invariant](WalkExecAllState.lean) records the unread suffix
in the original caller memory. [Caller-byte preservation](WalkExecAllReadMemory.lean)
recovers that suffix in the current machine, even after a bank push.
A successful read advances the stream cursor by exactly the width byte.
The [cursor write](WalkExecAllStreamCursor.lean) preserves all live cells.
The usual final stream check still rejects unused input.

[ARG and LOADCOMPACT](VerifierStreamCompact.lean) use the same linked
CompactSize reader as program operands. Only the unread witness bytes
need a mapping. A failed decode can already have advanced the cursor.
[LOAD32](ExecPolicyLoad32.lean) debits before reading, while ARG and
LOADCOMPACT debit after parsing the prefix. The [writer proof](WalkExecAllStreamWrite.lean)
separates the receipt stores from the cursor update and reuses one
argument for both orders. All three cover all 16 destinations.

For signed UNPACK, the [reader](ExecPolicyScriptDecode.lean) accepts
an empty input as zero. A ninth byte may contain only the sign bit.
The [writer](ExecPolicyScriptEncode.lean) produces the unique encoding
of the decoded word. [Comparing the bytes](ExecPolicyUnpackCompare.lean)
rejects negative zero and redundant sign bytes. The conversion charge
is one unit for up to eight bytes and two for nine. A failed conversion
skips the debit. The [final writer](WalkExecAllPackCompactWrite.lean)
handles both register replacement and a bank push for PACK and PACKCOMPACT.

The [paired predicates](WalkExecAllPair.lean) read both selectors from
the same register file, banks and loop ordinal. The [first operand](WalkExecAllPairRetained.lean)
survives the second read even when the two spans overlap. For equal,
nonzero lengths, EQUAL calls [`memcmp`](Libc/Compare.lean).
The [call contract](Link/Compare.lean) requires preserved mapped RAM
and a sign-extended C `int` that is zero exactly when the bytes agree.
All three results use the [same writer](WalkExecAllPairWrite.lean)
for registers and the queue.

The [five byte operations](WalkExecAllByte.lean) share a 520-byte
stack buffer. The [prefix invariant](ExecPolicyBytePrefix.lean) states
which bytes are complete after each iteration. A store preserves both
sources, the descriptors and the saved registers. The writer can then
replace an input register or append to the bank that supplied it.

The [slice handler](WalkExecAllSlice.lean) begins at
[word 4153](VerifierExecSliceEntry.lean). The [scanner and operand reader](WalkExecAllSliceRead.lean)
agree on the two or three field bytes of a compact slice and the
four bytes of an extended slice. An indexed read needs a live loop ordinal.
The charge is one unit per eight bytes of output, rounded up. A
[program read](ExecSliceProgram.lean) checks the end position before
passing a pointer into the decoded leaf to the writer. A scalar read
checks the source and output bounds before [padding](ExecSlicePad.lean)
and [extracting the field](ExecSliceBits.lean). Both paths support
every destination, including a failed push to bank zero.

[JOIN_BITS](WalkExecAllJoinBitsFields.lean) recovers the output width
from the high bits of the two selectors and the shift byte. It reads
two spans of at most eight bytes each. A [shift of 64](ExecJoinBitsShift.lean)
requires a zero high word. The [integer writer](ExecWriteUint.lean)
emits one to eight bytes in big-endian order, rejecting a value that
would lose high bits. Its 16-byte stack frame accounts for the extra
space below the base switch.

[SHA256STREAM](WalkExecAllShaRelease.lean) includes the short form
for hashing from the implicit IV. The [header](WalkExecAllShaHeader.lean)
selects the mode, output width, state, framing and count. The
[charge](WalkExecAllShaCharge.lean) covers expanded spans and blocks,
including pending bytes and final padding. The ordinary digest route
uses the installed SHA256 service. The [resume path](WalkExecAllShaResume.lean)
runs the linked implementation. The [result](WalkExecAllShaRecord.lean)
includes one hash call and the number of processed blocks. Streaming
has no 1,024-byte preimage cap. The cumulative count must stay below
2⁶¹ bytes. CHAIN retains a 1,024-byte limit per round, including its
prefix, counter and state.

FRAMED applies to both SHA256STREAM and JOIN. The [framing rule](../RegScript/Extensions/StreamingSha.lean)
prefixes each expanded element, even an empty one, with its eight-byte
little-endian length. The prefix counts toward the output length or
hash input. A plural pop therefore frames each of its members.

[JOIN dispatch](ExecJoinSelect.lean) selects the scalar copy for one
unframed selector below `0x80`. It pays no JOIN charge beyond dispatch.
[Vector JOIN](WalkExecAllJoinBody.lean) charges for the encoded selector
count, then for the expanded span count, then for the output length.
A selector can [pop several values](WalkExecAllSegmentAppend.lean)
from bank zero. The [loop invariant](WalkExecAllSegmentState.lean)
keeps earlier spans readable even if their bank slots are no longer
live. Later selectors use the new bank size. The
[return proof](WalkExecAllJoinReturn.lean) transfers that table to
the copy loop before any destination write can reuse a source slot.
The empty list produces an empty value.

[DIGITS](WalkExecAllDigits.lean) takes an implicit zero bit offset
for tags `62–7f` and reads an explicit offset otherwise. It checks
the final bit position before charging. The [loop](ExecDigitsBits.lean)
starts field `i` at
`offset + i * width`. It reuses the slice proofs for one-byte and
two-byte reads. A [source placement proof](WalkExecAllPairRetained.lean)
keeps the whole input outside the output buffer. A failed lookup,
invalid range or short budget cannot reach the writer.

[REDUCE](WalkExecAllReduction.lean) uses [headers `0xa0` through `0xaf`](../../register-script.md#byte-strings-arithmetic-and-hashing).
The [linked dispatch](WalkExecAllBaseCalls.lean) follows
[`OP_REDUCE`](../../interpreter/values.c#L226-L227) into `reduce_bytes`.
The short form packs a five-bit pivot and the output width into
one byte for L1. In the long form the high flag bit selects a
second vector. Otherwise the selector byte itself is the pivot.
For L0, L2SQ, LINF, DOT and HAMMING, the
[loop invariant](ExecReductionLoopIterate.lean) tracks a fixed pivot or
a second cursor alongside the unread suffix and the accumulator. At
520 pairs the dot product is at most 520 × 255², which fits in 32 bits.

L1 processes [groups of sixteen](ExecReductionL1Group.lean). For a
pivot, [the linked memset call](ExecReductionL1Fill.lean) fills a
16-byte stack buffer once. The right cursor advances by zero bytes
for a pivot and sixteen for a vector. The [group proof](ExecReductionL1Run.lean)
combines each prefix sum with the remaining fold. The
[tail](ExecReductionL1Tail.lean) handles zero to fifteen bytes and
reloads the flags. Both loops use the [signed difference](ExecReductionDistance.lean)
of two zero-extended bytes. The [output loop](ExecReductionWrite.lean)
rejects any result that exceeds the requested one to eight bytes.

For [VERIFY_EQUAL](WalkExecAllVerifyEqual.lean), the header selects
the first register. The [tag reader](ExecVerifyEqualRead.lean) can
read a selector, a short literal, or a literal whose length follows
`0xff`. The first span survives the second lookup, including aliases.
The [comparison](ExecVerifyEqualCompare.lean) uses the same `memcmp`
contract as EQUAL. Success resumes with the original cells and the
updated receipt.

The [bank row invariant](WalkExecPushRows.lean) ties each logical bank
to the scanned descriptor, storage address and current count. A funded
write to destination 15 selects the next free slot. Its [length store](WalkExecAllPushBorrow.lean)
leaves the source intact even when the source is a live value in the
same circular queue. The [linked writer](PushRun.lean) copies the bytes
and increments the count. [Later reads](WalkExecAllPushBanks.lean) see
both the appended value and all previously live values. The
[`memmove` proof](Libc/Move.lean) justifies reading each source byte
from the original RAM.

[Bank dispatch](WalkExecAllBankStep.lean) runs the linked kind and
bank ID selection against the [release operations](WalkExecAllBankModel.lean).
WRITE shares the push path. With a full ring it reuses the head slot,
advances the head and leaves the count unchanged. The next BREAD sees
the new value at age zero. [Cursor resolution](ExecBankCursorModel.lean)
updates the cursor before the indexed operation. All these paths use
the current ring layout, including after an earlier pop or overwrite.

## How does packed batch dispatch use a reader?

The [batch ID proof](BatchId.lean) starts at word 1167 of the
[verifier image](../RegScript/RV/Verifier/Image.lean). Two instructions
prepare the arguments. The call at words 1169–1170 enters
[`rs_byte` at word 2548](../RegScript/RV/Verifier/BatchId.lean).
The status branch and ID tests continue on the same Sail state and
RAM. The ID decision takes at most 28 retired instructions,
independent of consensus work charges.

| Unread input | Decision | Cursor |
| --- | --- | --- |
| Empty | Return invalid | Unchanged |
| `ff` on a continuation | Return complete without loading the count | Advance one byte |
| Any other ID at least the count, including an initial `ff` | Return invalid | Advance one byte |
| ID below the count | Reach word 1181 with the index in a0 | Advance one byte |

The routine count is at most 255. Only paths that inspect it need its four bytes
mapped in memory. The byte read can change just the cursor and the
one-byte result on the stack. EOF leaves RAM unchanged at this point.
On terminal paths [the epilogue](BatchReturn.lean) restores the link,
all twelve saved registers and the stack pointer. Starting at word
1167 with a valid 176-byte frame, this takes at most 43 instructions
including the ID decision. [The release proof](VerifierBatch.lean)
checks each layout obligation against the committed text.

[`batch_first`](VerifierBatch.lean) starts at `rs_batch_visit` (word 1131).
It constructs the frame, loads the deque pointer and checks the
[RESTORE guard](BatchGuard.lean). For `0x5e`, the definition flag is
read first. Only a zero flag requires the call count in RAM. A nonzero
flag or count returns invalid within **42 instructions**. The rejection
proof (`Guard.reject`) needs no mapped program or live reader. It
checks the exact final RAM, including the thirteen spill stores.

With both fields zero, RESTORE resumes the ordinary prologue. The
[entry assumptions](BatchEntry.lean) describe the return PC, mapped
stack, machine field and separation from the reader, program and
count. Outside the frame only the cursor can change. The following
bounds include the guard when applicable.

| From function entry to | `0x5c` or `0x5d` | `0x5e` |
| --- | ---: | ---: |
| Valid index | 64 | 68 |
| Return after a terminal ID decision | 79 | 83 |
| Scan, zero arity, post-argument check | 71 | 75 |
| Scan, positive arity, first argument | 73 | 77 |

[`Batch.FromEntry.parse`](BatchParser.lean) applied to `batch_first`
connects the same decision to [the release parser](../RegScript/ReleaseBatch.lean)
when the count equals the length of the arity list. An initial `ff`
rejects the empty batch. A continuation `ff` finishes the list with the
remaining bytes untouched. A valid ID reduces `record` to `readArgs` for
that ID's arity. The scan proof below handles the arguments.

[`Batch.FromEntry.scan`](BatchScan.lean) goes further for a valid
ID in scan mode. Assume the directory points to a descriptor array
with a 32-byte stride, the selected arity byte at offset 26 matches
the release list, and both loaded fields are mapped and disjoint
from the stack and cursor. The proof checks the two loads and the
branches that skip the execution debit and RESTORE mask. A zero
arity reaches the post-argument path. A positive arity reaches
the first argument with the index initialized to zero. The actual
arity byte and the parser's `readArgs` count agree in both cases.

[`Batch.FromEntry.execute`](BatchExecute.lean) uses the same descriptor
lookup with the execution flag set. Its `Bookkeeping` hypotheses apply
only to the selected header, and include separation of the arity byte
from any preceding writes.

* CLOBBER reaches the arity load without changing the post-ID RAM.
* BATCH checks the remaining balance. Zero returns failure to the
  saved caller with the ID consumed and all three counters unchanged.
  [A funded call](BatchDebit.lean) subtracts one, adds one to spent
  and increments dispatches. The first two values agree with
  [the imported debit](../RegScript/CSourceCharge.lean). Both additions
  wrap at 32 bits.
* [RESTORE](BatchRestore.lean) writes the low halfword of the return
  mask XOR 32767 to the preserve field. Sign extension on the load
  does not change the stored result.

The execution proof gives the exact RAM at the arity branch or the
zero-budget return.

## How far does the argument loop run?

[The two word reads](BatchPair.lean) follow the release parser's
canonical ULEB32 calls. Either failure returns to the caller with the
cursor advanced through the failing read. A second-word failure
retains the first value. [Selector zero](BatchLiteral.lean) checks the
520-byte limit and runs `rs_take`. Truncation leaves the cursor at the
payload start. A valid span advances to the next scan iteration or
the execution debit. [A nonzero selector](BatchCursor.lean) calls
`rs_cursor`. In scan mode it bounds the selector by twice the cursor
count, writes the selected bank byte into the 32-bit output slot and
[returns without reading the age arena](BatchBank.lean). A selector
over the limit returns failure to the caller without writing the slot.

[`Batch.FromEntry.arguments`](BatchRecord.lean) composes the scan from
function entry through a successfully parsed record,
including arity zero. It proves the exact suffix, the write footprint
and arrival at the definition-order check. The bound is
`guardSteps + 73 + 151 * arity` instructions. [The induction](BatchLoop.lean)
rechecks the descriptor byte after every argument. During execution
[the argument loop](WalkExecAllArgBankLoop.lean) tracks the cursor
updates and register writes for literal and bank arguments.

[`Batch.FromEntry.scanRecord`](BatchOrder.lean) continues through the
definition-order check. Only a call inside a definition loads the
body pointer. If it is at or above the reader's data pointer, the
saved caller gets status 2. Otherwise a single call returns 1, and
a BATCH continues at the ID read with bit zero of `s4` set. The
definition byte and any needed body pointer must be mapped and
disjoint from the stack and cursor.

The [push proof](BatchInvokeRun.lean) starts after argument processing.
It checks the call count and both depth limits, saves the
[reader fields](BatchInvokeFields.lean) and installs the callee span.
The [linked visitor](VerifierInvoke.lean) reuses the value of `s2`
established during ID selection to return
`COMPLETE`. Rejection returns `INVALID` before the first push store.

## Which parts of packed preflight run together?

[`deque_preflight`](VerifierDequeMain.lean) starts at the first
instruction of `run_deque_program` (`0x10664` in the release image).
The [caller](WalkDequeInput.lean) supplies the program, machine,
workspace pointer, budget, constants, return address and stack space.
The [prologue](WalkDequeTransfer.lean) saves thirteen words, builds
the reader and clears 1880 bytes. [Initialization](WalkDequeInitial.lean)
derives the frame, reader and initial counters for the rest of
preflight. All inputs satisfying the caller contract are covered,
including truncated programs and explicit bank tables.

* A malformed program or failed debit returns false. A preflight
  success marker returns true. Both restore the caller's saved registers.
* A complete scan reaches `0x10cc4` with the frame live. The
  [outcome](WalkLayoutOutcome.lean) retains the depth summaries and
  [directory in RAM](WalkRuntimeDirectory.lean), including the program
  addresses, routine spans, return masks, cursor bindings and bank rows.

[ThroughFills](Link/Fill.lean) requires a Sail run to `memset` at
`0x40004`, a mapped destination and a checked return address. The
preflight proof continues for every ABI-preserving return with the
specified bytes filled. This includes the return from the
[linked fill loop](Libc/Fill.lean).

[`deque_arena`](VerifierDequeMain.lean) extends the same entry proof
with a [mapped workspace](WalkArenaWorkspace.lean). Its slot count
includes 15 registers and up to 1000 preallocated stack cells.
The cell width may be 1 through 520 bytes. After a complete scan
the verifier [clears the 30 length bytes](WalkArenaClear.lean).
The [storage choice](WalkArenaSelect.lean) follows from the directory
and workspace header. The omitted table requires 520000 payload bytes.

| Bank layout | Linked behavior |
| --- | --- |
| Any array | Request `calloc(1, size)` even if the workspace has room |
| No arrays and `size ≤ preallocated cells × cell width` | Use the payload just beyond the named registers and keep a null owner |
| No arrays and too little space | Request `malloc(size)` |

[`deque_allocate`](VerifierDequeMain.lean) follows both allocator
links. A [null result](WalkArenaFailure.lean) sets the workspace error
and returns false. [Successful paths](WalkArenaStorage.lean) reach
`0x10ee4` with the storage and owner pointers. The
[host contract](WalkArenaAllocation.lean) allows arbitrary initial
bytes from malloc and requires zeros from calloc. It gives each
return a [concrete Sail witness](Link/Host.lean). The caller must
supply fresh mapped storage for later use and show separation from
the live frame. A nonnull allocation must also miss the eight-byte
page tracker pointer at offset 72 of the verifier table. The allocator
implementations remain outside the proof.

## How far does execution agree with the release interpreter?

[`deque_main`](VerifierDequeMain.lean) follows the [cursor clear](WalkArenaCursors.lean),
[main reader initialization](WalkExecMemory.lean) and [first call](WalkExecInvoke.lean)
to `rs_walk_step` in execution mode. The reader starts at stack offset
10088. Its register shadow occupies the former scan reader at 10560.
[Resident mode](WalkExecLoad.lean) requires a mapped, null page tracker
pointer. The driver loads it into `s3` (`x19`) once. It survives each
call under the ABI. The ordinary and [batch](WalkExecBatchCode.lean)
paths test that register before calling the walker. Scheduled reads
with a nonnull tracker have separate source and emulator checks.

[`deque_run`](../CheckSailRelease.lean) compares the returned Boolean
with `Extensions.run ctx` for these paths, given the entry contract,
workspace separation and matching stream counters.

| Path | Observed result |
| --- | --- |
| Malformed program or failed admission debit | False |
| Success marker in a routine or main | True, even with unused stream bytes |
| [Empty main](WalkExecEmptyResult.lean) after a complete scan | True exactly when the stream is exhausted |
| [Nonempty main without dispatch budget](WalkExecDepleted.lean) | False after fetching the first header |

The last two cases follow [cleanup](WalkExecFree.lean) through the
transfer to `free` with the actual owner pointer and return through
the caller's saved frame. A null allocation instead sets an error
and returns false. The theorem keeps this resource failure separate
from the interpreter result.

The headers `5a` and `5b` terminate scanning with SUCCESS. The
[linked dispatch](VerifierMarkerDispatch.lean) consumes no operand.
The [control classifier](WalkExecControlBytes.lean)
excludes both headers from paid ranges, even when another
byte follows. The [policy table](VerifierExecPolicy.lean) separately
maps the unused internal indices 30 and 31 to the false return.

The [policy frame](ExecPolicyFrame.lean) uses 640 bytes. With the
112-byte walker, this occupies [752 bytes](WalkExecEffectMemory.lean)
of the mapped region below the deque frame before nested calls.

[`release_metered`](../CheckSailRelease.lean) handles nested IF and
REPEAT with a zero initial outer ordinal.
The [range proof](WalkExecMeteredRange.lean) tracks up to four
loop frames and 32 branch frames. A loop header counts as one
dispatch and costs
`1 + ceil(body bytes / 8)` work units. The walker then executes
the body `last + 1` times. The [return path](WalkExecRepeatEnd.lean) decrements the
saved count and either rewinds the reader or restores the parent
limit, suffix and ordinal. No extra dispatch is charged for either
transition. The [release replay](WalkExecMeteredReplay.lean)
derives the same totals from the interpreter's fold over ordinals.

Each IF costs one work unit and one dispatch. The [linked
handler](WalkTruthHandler.lean) checks both CompactSize lengths
and evaluates a literal byte, a zero span or the active loop
ordinal. The [source proof](SourceImmediate.lean) reads literal
and zero data from the [linked tables](SourceTables.lean) and
distinguishes the first visit from an inactive loop. The
[branch step](WalkExecBranchRun.lean) executes only the selected
arm and resumes after both arms. Either arm can be empty.
Preflight still scans both. The range witness requires a defined
condition and covers only the selected arm for each visit.

[The register IF step](WalkExecBranchMachine.lean) starts at a live
walker with a matching [register view](SourceRegisterView.lean).
It compares the release action with cleanup or entry into either
arm. A dirty register uses its [shadow](SourceRegisterShadow.lean).
A clean register uses its [workspace cell](SourceRegisterResident.lean).
The view bounds a clean value by the cell width. The proof requires
the end of the register area to fit in an RV64 pointer. A value
of any length other than eight fails the condition check.

[The general IF step](WalkExecBranchSource.lean) compares one
dispatch for **any selector byte** with `ReleaseReplay.enter`.
The [source theorem](SourceRead.lean) matches `rs_source` to
`ReleaseMachine.source`. It assumes both the register view and
a [live bank view](WalkExecBankView.lean) that survives changes
to scratch, frames, metering and ordinal bytes. Outside loops the
activation byte must be zero. Success preserves both views and
the enclosing ordinal. Missing values, bad lengths and exhaustion
lead to cleanup.

[Bank selectors](SourceBankRead.lean) use three bits for the bank
and three for the mode. Modes zero through five are ages from the
newest value. Mode six uses the current loop ordinal as that age.
Mode seven uses the ordinal from the oldest value. The
[direction proof](SourceBankDirection.lean) shows why reversing
the index with a 32-bit addition and reversing it again with a
64-bit addition gives the original ordinal. The
[ring lookup](SourceRingSlot.lean) wraps once at capacity. The
[slot proof](SourceSlotRead.lean) covers the implicit bank's
length table, a fixed width and a two-byte length prefix.
An IF over a bank requires eight bytes and tests whether any
byte is nonzero.

[`release_sources`](../CheckSailRelease.lean) checks a complete
metered main starting with [empty registers and the initial bank values](WalkExecSourceMain.lean).
The [bank view](WalkExecMoveBank.lean)
survives writes to the register payloads on both storage paths.
The [preflight proof](WalkRuntimeBanks.lean) distinguishes a null
length-table pointer for explicit banks from the separate table
for the implicit queue. [Storage setup](WalkExecBankSetup.lean)
derives the view from the parsed bank plan, the actual rows and
the allocator contract. Every explicit array begins with all slots
live. A fixed-width array contains zero-filled values. A variable
array contains empty values. Other queues and registers start empty.

The [range proof](WalkExecSourceRange.lean) carries the views across
IF, REPEAT and VERIFY. An eight-byte fixed array can supply a
false condition. An empty register, missing element or zero-width
loop rejects execution. The [linked proof](WalkExecRejectExecute.lean)
and [release replay](WalkExecRejectReplay.lean) agree even if the
budget runs out before the error. On loop exit the proof checks
the activation byte, so an ordinal of zero cannot by itself authorize
another loop-relative read. The [full-state rules](WalkExecAllRelease.lean)
extend this case to mutable banks and registers.

On success the [receipt proof](WalkExecResultMetered.lean) accounts for
the directory fee and every funded visit. The dispatch and two hash
words accumulate from their entry values using 32-bit arithmetic.
With zero initial activity counters the five fields equal
`ReleaseInterpreter.bodyReceipt` for the work left after the program
debit. The [return through free](WalkExecResultWords.lean) requires
the host to preserve the machine's 20 receipt bytes in addition to
the saved stack region. Failure promises no machine receipt.

[`pooled_sources`](../CheckSailRelease.lean) follows early scan exits
and both verdicts for mains in this subset from deque entry to the
pooled caller. It assumes authentication and the initial program debit
have already taken place. The [write bounds](WalkExecCallerBytes.lean) exclude
the mutable machine, the deque stack, the workspace tables, the
register payloads and the resident or allocated bank arena. From those bounds the proof recovers the
[caller frames](InputCaller.lean) and workspace fields needed at
return. The allocator must keep new storage disjoint from both
caller frames and the public receipt. The host must preserve live
caller memory and the public receipt over `free`. The linked
[storage paths](InputPaths.lean) and [rejection proof](WalkExecRejectExecute.lean)
cover these cases.

| Outcome on the resident workspace backend | Public return | Balance |
| --- | --- | --- |
| Rejected during preflight | False | Zero |
| Early SUCCESS with successful cleanup | True | Remaining work after the directory fee |
| Backing allocation returned null | False | Zero |
| Insufficient work, invalid source, false VERIFY or leftover stream bytes | False | Zero |
| Workspace error after execution | False | Zero |
| Successful execution and cleanup with either backing | True | Remaining work in the release receipt |

On success a supplied output gets all five release receipt words.
On failure [all 20 output bytes remain zero](InputReceiptBytes.lean).
The deque theorem starts with the output cleared. The public theorem
[derives that fact](InputPrefixMemoryOutput.lean) from the linked stores.
The receipt must be separate from the balance, stack, program, read-only
data and the entire workspace, including its resident slots. The
[workspace bound](InputDebitLayout.lean) keeps the one-past address
representable in a 64-bit register.

An unframed JOIN with a single scalar selector uses the [copy kernel](PolicyDataRelease.lean).
The wire instruction is `6D 01 ss`, where `D` is the destination nibble and
`ss` is the selector. The kernel retains internal kind 21. On the wire,
`bD 15` is a [SUCCESS marker](WalkExecProgramBytes.lean).

For an ordinary register destination, the selected span can come from
a [register](PolicyDataRegisterSource.lean), a [one-byte literal](PolicyDataLiteral.lean),
a [zero-filled span](PolicyDataZero.lean) or the [innermost loop ordinal](PolicyDataOrdinal.lean).
The [resident writer](PolicyDataResident.lean) requires the span to fit the
supplied register width. Its `memmove` preserves the original bytes on
a self-copy. The dispatch costs one tick regardless of length.
A framed JOIN or a pop still uses the segment reader.

The [segment readers](VerifierExecSegmentEntry.lean) save six registers
in a 64-byte frame. [CHAIN](ExecHashChainPacked.lean) takes the
selector count from the packed seed or an extra count byte. It
passes the count in a register, as do JOIN and SHA256STREAM. The
[loops](VerifierExecSegmentSelect.lean) call `append_segment` with a
pointer to the current output count. Its
[16-byte frame](ExecSegmentAppendFrame.lean) preserves the return address
and machine pointer. A [single source](ExecSegmentSingle.lean) advances
the count on success. A [plural pop](ExecSegmentPlural.lean) checks the
remaining space and bank count before shortening bank zero, then writes
the suffix descriptors in forward order. The [two charges](ExecSegmentChargeCode.lean)
use the selector count and the expanded descriptor count respectively.

[VERIFY](WalkExecVerifyRun.lean) reads a selector with the shared
[operand reader](SourceOperand.lean). The dispatch costs one unit. The [truth
test](ExecPolicyTruth.lean) accepts any span containing a nonzero
byte, including a final `0x80`. An empty or all-zero value fails.
The [handler proof](ExecPolicyVerifyRun.lean) preserves the work
balance. NOT, BOOLAND and BOOLOR share the first-byte shortcut and
OR reduction. They also cost one dispatch each.

The [VERIFY example](WalkExecVerifyExamples.lean) loops 256 times.
IF selects literal one when the ordinal is zero and the ordinal
itself on every later visit. The loop header costs two work units.
Each visit costs one for IF and one for VERIFY. The proof checks
**514 work units and 513 dispatches**. It also checks a failure
after a successful VERIFY and one outside the loop.

For a full program use `SupportedMain.ofBytes` with a proof of
`programBytes program = true`. The classifier accepts preflight decisions
that terminate before main execution. Otherwise it checks that main
contains only supported control instructions, including VERIFY.
A failed check supplies no witness and says nothing about consensus
acceptance. For a control suffix alone, pass
`.ofBytes (by decide +kernel)` as the `SourceRange` argument. The
[byte check](WalkExecControlBytes.lean) inspects both arms and each
encoded loop body once. The
[composition proof](WalkExecSourceCompose.lean) supplies either
metering for all visits or a path to the first failure. The
[examples](WalkExecSourceExamples.lean) include four nested loops
whose full execution would visit the innermost pair 2³² times.
A manual witness can also leave skipped or unreachable code outside
this subset. Both approaches still require preflight to scan the
whole program.

The [bank example](WalkExecSourceExamples.lean) starts with the
wire bytes `01 88 10 03`, admitting one array of three eight-byte
elements. Its three-visit loop tests modes six and seven on every
visit, running VERIFY once and skipping the other arm. A final IF tests
age two. Admission costs one unit. The loop header costs three, each
visit costs three and the final IF costs one. The main takes **13 work
units and 11 dispatches**. Two more programs fail on the fourth lookup
in a three-element array and on a mode-six read just after loop exit.

The [checked examples](WalkExecMeteredExamples.lean) use main bytes
after admission. For `50 02 06 53 30 02 00 52 11 52 11` the six-byte
loop body tests the ordinal. Visit zero selects the empty false arm.
Visits one and two each execute VERIFY on literal one. The header
costs two units, the visits cost one, two and two, and the final
VERIFY costs one. That gives **8 work units and 7 dispatches**.

Main bytes `50 02 05 50 01 02 52 11 52 11` run a two-visit loop three
times, then a final VERIFY. Each inner loop costs four units. The
outer header costs two and the suffix costs one. The total is **15 work units
and 11 dispatches**.

[`release_short_call`](../CheckSailRelease.lean) proves a false return
for a funded first call with local literals when its budget cannot
reach the first instruction of the callee. The [cutoff](WalkExecArgCost.lean)
adds the directory fee, one header unit, one extra unit for BATCH
and `1 + ceil(length / 8)` for each argument. For example, two nine-byte
literals cost six units together. A direct call needs seven units
after the directory to load both. At seven units the callee fails
its first debit. At eight it can start.

The [interpreter proof](WalkExecCalleeReplay.lean) shows why a
zero-size declaration cannot evade that debit. It aliases a previous
nonempty routine. The [machine proof](WalkExecArgReject.lean)
includes a failed record debit, a partial list of copies, and
[entry into the selected routine](WalkExecCallee.lean) at exactly
the cutoff. The theorem uses the [call assumptions](#how-far-does-a-routine-call-run)
below and derives the selected span and compiled code from preflight.

The [full-state comparison](WalkExecAllRelease.lean) covers funded
execution and the [public theorem](../CheckSailRelease.lean) checks
the receipt. The [decoder proofs](#what-do-the-paged-abi-proofs-cover)
separately check the linked Zstd entry points and their outputs.

## What runs after a funded header?

[`deque_launch`](VerifierBankLayout.lean) establishes the [main reader,
empty call stack, program and budget](WalkExecInitial.lean) from the
original caller. It assumes the machine's program base equals the wire
pointer. The workspace and any new allocation must be separate from
both the program and the constant image. [`deque_dispatch`](VerifierBankLayout.lean)
checks the first debit and jump to the selected packed handler. A
[completed scan](WalkExecDispatch.lean) rules out a first byte that
would immediately signal success.

[`deque_resume`](VerifierBankLayout.lean) starts at the driver's
`WALK_MORE` check with a [matching reader and return stack](WalkExecDriverState.lean).
The [calculation](WalkExecDrive.lean) predicts which PC comes next
and [the proof](WalkExecDriveRun.lean) follows the linked instructions.
Each recursive step removes one suspended reader.

| Condition | Control flow |
| --- | --- |
| No pending call, unread bytes, or depth differs from the saved depth | Call `rs_walk_step` again |
| Reader exhausted at the saved depth | Pop one call and restore the caller's offset, length and cursor |
| Plain call returned | Check again for an enclosing return |
| BATCH call returned | Read the next ID, treating `ff` as a terminator |
| BATCH terminator | Check again for an enclosing return |
| Missing or invalid ID | Reach the failure cleanup with the original owner |
| In-range ID | Reach the next descriptor lookup |

The [last pop](WalkExecMasks.lean) clears both register masks. Nested
returns retain them. All 255 return rows fit below the saved registers.

## How far does a routine call run?

[`deque_call`](VerifierBankLayout.lean) starts at a funded `rs_walk_step`
with a matching active reader. It handles CLOBBER, BATCH and RESTORE,
including nested RESTORE rejection. For an in-range ID with no
arguments, [`deque_nullary`](WalkExecNullary.lean) uses the original
directory parse, the recorded depth summary and an intact descriptor
table. It follows both debits where applicable, checks the call and
control-stack limits, and reaches cleanup or the [next driver
decision](WalkExecEnter.lean). [`deque_visit`](WalkExecVisitRun.lean)
handles the corresponding zero-argument case from a resumed BATCH.

The [argument loop](WalkExecArgLoop.lean) proves every iteration for
local literals. The [visitor](WalkExecArgEnter.lean) skips the loop
for zero arguments and preserves the reader position. Each iteration
reads the two ULEBs for a value, checks its span and [charges the value](BatchPaymentWrite.lean)
before calling `rs_write_value`. The [register route](BatchWriteRoute.lean)
checks the index and length before entering the inlined `write_cell`
body. The [writer proofs](VerifierPayment.lean) start at its 48-byte
frame setup. Destinations 0 through 14 select register slots.
Destination 15 takes a separate [bank push path](PushRun.lean).

| Branch | Checked result |
| --- | --- |
| [Preservation bit set](CellWriteShadowRun.lean) | Copy into the shadow slot, set its length and OR the dirty bit |
| [Ordinary value fits](CellWriteResidentRun.lean) | Copy into the workspace slot and set its length |
| [Ordinary value too wide](CellWriteExternal.lean) | Load the indirect store address and arguments. On return, set the length only for a nonzero result |

Empty values skip the copy. [`ThroughMoves`](Link/Move.lean) checks
the actual `memmove` call and models overlapping spans using the input
bytes. It quantifies over all returns satisfying the copy and register
contract. The [linked loop](Libc/Move.lean) supplies such a return in
the public execution. The external store theorem keeps the callback's
returned memory, including on failure. It assumes preservation of the
writer's saved registers and spills. The implementation of that callback
remains outside the proof.

[Resuming the visitor](BatchWriteResume.lean) requires the saved
visitor state and descriptor arity to survive the write. The
[register view](WalkExecRegisterView.lean) reads dirty registers from
the shadow and clean ones from the workspace. A preserved register
keeps its original value until its first write. An ordinary register
must be clean.

[`deque_literals`](VerifierBankLayout.lean) starts at an active reader
and checks the header, ID, record charge, argument writes and routine
push through the next driver decision or failure cleanup.
[`deque_first_literals`](VerifierFirstCall.lean) starts at the entry
of `run_deque_program` when the first instruction of main is such a
call. The pool clear establishes both zero masks. The parsed directory
supplies the arity bound. The proof requires the selected descriptor
and depth summary, a funded header, the literal parse and another
[48 mapped stack bytes](WalkExecWriteSpace.lean) for the writer.
Fresh storage must also avoid the workspace. Every value must fit the resident width, or the width
must be 520.

[`release_first_literals`](../CheckSailRelease.lean) uses the actual
release services. Successful argument loading relates all 15 registers
and the remaining work to `ReleaseBatch.loadArgs`. It preserves the
sum of spent and remaining work modulo 2³² across argument charges.
[End of main](WalkExecComplete.lean) checks the stream and retains
the work and dispatch counters before `free` for any completed main
reader with no remaining control or return frames. The [return driver](WalkExecBody.lean) can unwind through several
callers and reach the next BATCH lookup.

The width-520 [full-state comparison](WalkExecAllRelease.lean) covers
[arbitrary argument lists](WalkExecAllArgLoad.lean), including cursor
movement followed by a failed lookup or debit. A zero-arity record
skips the writer. [RESTORE](WalkExecAllArgRestore.lean) keeps the
protected resident values even as their shadow slots change.
[Batch replay](WalkExecAllBatchReplay.lean) uses the updated state for
each later record until the visitor consumes the terminator.

The [routine contract](WalkExecAllRoutineBody.lean) starts at the first
instruction with the caller suspended. Its two exits are the driver
return test and failure cleanup. [Depth induction](WalkExecAllRoutineSteps.lean)
proves this contract for every call. The measure is the number of
directory entries minus the number of suspended callers. When it
reaches zero, admission cannot push another frame. Each successful
push decreases the measure. BATCH records run at the same depth after
each return, with a separate induction on the remaining records.

[Routine entry](WalkExecAllRoutineScope.lean) carries the enclosing
IF frames, loop ordinals, saved reader and register protection into
the same instruction rules used by main. The [scan proof](WalkExecAllInherited.lean)
justifies the inherited depths. The directory supplies the new base
for instruction offsets, including SIGHASH. The [cursor](WalkExecCursor.lean)
uses the saved depth to distinguish the end of a nested range from
the driver test that returns to a caller.

## How is the header admitted?

[`header_preflight`](VerifierDequeMain.lean) starts at `0x106f4` in
the release image, just after the caller installs the deque pointer.
It needs the initial reader, saved caller registers and
[memory facts](WalkHeaderMemory.lean) including the empty cursor
and call counts. It allows any input for which a funded header
has zero declared banks.

| Header result | Checked effect |
| --- | --- |
| [Malformed or truncated](WalkHeaderDecode.lean) | Return false with no debit |
| [Insufficient balance](WalkHeaderDebit.lean) | Return false with no debit |
| Funded with zero banks | Pay the routine count, [install the default bank](WalkLayoutDefault.lean) and run the directory and main scans |
| Funded with declared banks | Pay for the counts, [construct the bank table](WalkExplicitRun.lean) and continue with the same scans |

[Payment](WalkHeaderOutcome.lean) precedes the rest of the parse.
For example, a malformed first descriptor can return false after
the machine has paid for the full header. The result bounds all
other writes after header entry to the local frame and scan scratch
space. The prologue also stores the pool pointer in the machine.

For declared banks the [loop proof](WalkExplicitRun.lean) reads each
pair of ULEBs, checks capacity and the remaining cursor budget, and
[binds the cursor IDs](WalkExplicitCursors.lean) across the external
fill. A [prefix argument](WalkExplicitPath.lean) justifies the early
cursor rejection even though the parser checks the total at the end.
The [width test](WalkExplicitFormat.lean) accepts codes 1 through
1040 after removing the array flag. The [division guard](WalkExplicitQuota.lean)
proves the product fits before the [six stores](WalkExplicitStore.lean)
and the [offset update](WalkExplicitAdvance.lean).

[`directory_code.preflight`](VerifierPreflight.lean) starts after bank
decoding, at `0x109e8` for a nonempty routine directory in the release
image. A zero count bypasses both descriptor loops. The proof needs a
valid [header and bank prefix](WalkDescriptorPlan.lean), a matching
[reader and registers](WalkDescriptorEntry.lean), and the
[bank fields and program image](WalkDescriptorImage.lean).

The [descriptor proof](WalkDescriptorDecode.lean) runs the linked
ULEB32 and byte calls, including EOF and malformed encodings. It
checks [extended arities](WalkDescriptorExtended.lean), [short return
masks](WalkDescriptorPrefix.lean) and [explicit masks](WalkDescriptorMask.lean).
The [peeled first row](WalkDescriptorLeading.lean) rejects a leading
alias before reading the extension. This early check preserves the
result of parsing the entire directory. [Later rows](WalkDescriptorRun.lean)
can reuse a body but have independent signatures.

[`directory_code.reject`](WalkDescriptorScan.lean) proves that a failed
parse after the bank prefix returns false. A successful parse reaches
the [span and scan proof](WalkSpanScan.lean). Both the parse rejection
and [early scan return](WalkDescriptorScan.lean) need the saved caller
frame. Neither assumes a table of decoded descriptors.

[`span_preflight`](VerifierPreflight.lean) starts in `run_deque_program`
after the descriptor pass. In the release image the first instruction
is `0x10b10` with routines or `0x10b78` without them. It assumes a
successful [location parse](../RegScript/ReleaseLocations.lean),
the [entry state](WalkSpanScan.lean) with raw sizes and arities,
and the expected reader, program, bank, stack and constant data.

[Positive sizes](WalkSpanFresh.lean) call `rs_take`. A [zero size](WalkSpanAlias.lean)
copies the preceding pointer and length without consuming bytes.
The [loop proof](WalkSpanStep.lean) protects unread widths and
previously resolved pairs. [The main span](WalkSpanMain.lean)
takes the remaining bytes. This supplies the [single memory image](WalkDirectoryLoaded.lean)
for `packed_preflight` at the count load at `0x10b9c`.

[`span_reject`](VerifierPreflight.lean) handles a failed body split
after the first width has passed its nonzero check. Given the saved
caller frame, [the first oversized request](WalkSpanShort.lean) leads
to a [false return](WalkSpanReject.lean) even if an earlier body
contains a marker. The machine checks all spans before scanning.

| First decisive result | What the machine does |
| --- | --- |
| Malformed routine or main | Reaches `0x10d04` with `a0 = 0` and returns false |
| Marker in a routine or main | Reaches `0x10d04` with `a0 = 2` and returns true |
| All routines and main complete | Reaches `0x10cc4` with `a0 = 1` and the full summary table |

The [routine scanner](WalkRoutineScan.lean) clears both descriptor
words with a single store. On each continuing step it records the
largest REPEAT count and the largest IF count separately. The latter
is the total frame count minus the REPEAT count. [The depth proof](../RegScript/ReleaseScanDepth.lean)
shows these are exactly the maxima of the parsed instructions. The
[C loop](../RegScript/ReleaseDepthWalk.lean) and the Sail proof supply
their own sequences of visited states to that theorem.

For an adjacent identical pointer, [the copy path](WalkDirectoryCopy.lean)
loads and stores both depth words together. The [directory parser](../RegScript/DirectorySpans.lean)
proves the same start offset means the same body here. The new row
keeps its own signature. [Induction over the rows](WalkDirectoryRun.lean)
protects earlier summaries, skips every row after an early result and
passes a complete table to [the main scan](WalkDirectoryScan.lean).

The [memory proof](WalkDirectoryImage.lean) derives readability
throughout the scans from the initial fields and the bounds on
writes. [The early return proof](WalkSpanReturn.lean) additionally
needs the [saved ABI frame](WalkDirectoryReturn.lean) and follows
the status comparison through both stack adjustments and the return.
The entry proof supplies that frame for both bank paths.

## How far does the packed main scan run?

[`main_scan.preflight walk_preflight`](VerifierPreflight.lean) starts
at the two stack loads of the main pointer and length in
`run_deque_program`. It constructs a finite Sail trace to the branch
following preflight. Word offsets below are relative to `mainScanSite`.

| [Release scanner](../RegScript/ReleaseScan.lean) | `a0` | Next word |
| --- | ---: | ---: |
| Malformed | 0 | +26 |
| Complete | 1 | +10 |
| Marker | 2 | +26 |

The [initial stores](WalkPreflightInit.lean) clear the depths, definition
flag and cursor and install the data pointer and limit. No previous frame
contents are required. [One call](WalkPreflightStep.lean) covers every
header and the exhausted reader. This includes [both IF arms](WalkIfScan.lean)
and [call descriptors](WalkPreflightData.lean). A return of 3 takes the
backward branch and leaves a valid successor state.

[The loop proof](WalkPreflightRun.lean) follows the same transitions
as the [release grammar](../RegScript/CSource/ReleaseScanGrammar.lean)
with [`Extensions.reader`](../RegScript/Extensions/Instructions.lean).
Its bound of `74 * wire.length + 2` counts grammar steps. Each step
constructs its own instruction trace. To justify the next iteration,
the proof [recovers the active range](WalkPreflightMemory.lean) from
the whole wire, even after restoring a parent limit. The [write bound](WalkScanChanges.lean)
protects the input, constants and directory throughout the loop.

The caller supplies a [matching stack and register layout](WalkPreflightMain.lean),
a non-null program pointer, length below 2³², mapped and separated
memory and the directory contents. The result bounds memory changes
to the 472-byte reader and the 4,016 bytes below the stack pointer.
That stack bound covers a 112-byte outer frame and a 3,904-byte
[`rs_extension` frame](WalkExtendedFrame.lean) even in scan mode.
Directory construction, routine summaries and the path after the
status branch are covered by the [deque proof](VerifierDequeMain.lean).

## Which scan headers agree with the release decoder?

[`batch_scan_headers`](VerifierBatch.lean) proves
[`Batch.HeaderScan`](BatchHeader.lean) for CLOBBER, BATCH and RESTORE.
Start at `rs_batch_visit` with the header already consumed. All three
return the status of `ReleaseControl.frame` to the saved caller.
The [directory relation](BatchDirectory.lean) requires matching
arity and cursor counts, enough routine and return entries, and
a common allocation base for the reader and called body offsets
inside a definition. This last condition makes the marker comparison
work for aliases. RESTORE checks the definition flag before it reads
call depth. At the top-level scan, that depth must be zero.

## Can the caller resume at the right byte?

[`walk_scan.scan`](VerifierWalkEntry.lean) begins at word 1340, before
`rs_walk_step` reads a byte. It covers a live range starting with
CLOBBER (`5c`), BATCH (`5d`) or RESTORE (`5e`) in packed scan mode.
The [entry proof](WalkEntry.lean) saves seven registers and advances
the reader once. The [dispatch proof](WalkDispatch.lean) checks the
high nibble, computes index 3 and follows the sign-extended word at
`0x1bcac`. [Mapped read-only data](Link/Rodata.lean) ties that word
to the bytes of the same link. The range check then reaches the
[nested call](WalkBatch.lean).

| Release frame | `rs_batch_visit` | `rs_walk_step` | Reader at the caller |
| --- | ---: | ---: | --- |
| Invalid | 0 | 0 | No further read required |
| Parsed call or list | 1 | 3 (WALK_MORE) | Exact remaining suffix |
| Success marker | 2 | 2 | No further read required |

[The theorem](WalkScan.lean) restores the caller's preserved registers.
This branch uses the 112-byte outer frame and the 176-byte nested
batch frame. The [write bound](WalkFrame.lean) allows changes in the
common 4,016-byte scan region and the eight-byte reader position.
The caller supplies mapped
memory and separation, including protection of the jump-table slot.
The directory, cursor bindings and RESTORE fields must hold in the
memory calculated by the seven saves and the single position update.
These are explicit input conditions on RAM.

## When does the walk debit a header?

For a live reader, [`rs_walk_step`](VerifierWalkHeaders.lean) saves seven
registers and advances the reader past the header. Scan mode goes
straight to dispatch. Execution first [debits one work unit](WalkDebit.lean),
including for an immediate success marker. A zero balance returns
before the other counters are read. The proof checks the three 32-bit
stores against `CSource.Charge.debit`, including wraparound of spent
work and dispatch count.

| Header | Scan | Execution with no budget | Execution with budget |
| --- | --- | --- | --- |
| `fx` | Return 2 | Return 0 | Charge one, return 2 |
| Other headers | Dispatch | Return 0 | Charge one, dispatch |

[`walk_headers.scanHeader` and `.executeHeader`](WalkPacked.lean) cover
all 256 bytes through [the first switch](WalkSwitch.lean).
For immediate success they establish agreement with
`ReleaseControl.frame` for any suffix. For the other funded or
scanned bytes they establish the selected handler PC, the live
frame and the registers preserved so far. The switch tests REPEAT
(`50`), JOIN (`6x`), TRIM (`5f`), LOADPATH (`cf`) and SHA256STREAM
(`1x`) before indexing its fourteen signed table entries. The caller supplies mapped data and separation
from the stack, reader position and any debit stores.

The [grouped ALU scanner](WalkAluScan.lean) [reads both bytes](WalkAluLoads.lean) after
an `8x` header before checking the slot. Truncation fails. A slot at
or above 996 signals immediate success. The lower slots all scan as
instructions, including reserved Boolean operands that fail on execution.

## What does a base scan prove?

[`base_scan.run`](BaseScan.lean) follows `scan_base` from entry
to its caller's PC with an arbitrary unread suffix and a high nibble
below 16. The [two branch tests](BaseSelect.lean) select JOIN or
CHAIN as in the [imported C switch](../RegScript/CSourceScanBase.lean).
[JOIN and CHAIN](BaseVector.lean) skip zero or four bytes respectively,
then read a count and skip that many bytes. The [fixed path](BaseFixed.lean)
checks the zero-width mask and 16 bytes of linked read-only data.
For the active leaf, READ uses the shared fixed-width path. Packed
families with shorter encodings branch in the walker before this call.

[`walk_operands.preflight walk_headers`](WalkOperands.lean) starts at
`rs_walk_step` entry and compares the linked scan to `Grammar.step`
with `ReleaseRange.physical Extensions.reader` for 127 base headers
and 16 immediate markers. The [second switch](WalkOperandSwitch.lean)
has fourteen linked entries. The [shared path](WalkShared.lean)
handles READ. Dedicated readers determine the other operand lengths.

The [extension route](WalkExtendedRoute.lean) handles JOIN, TRIM,
LOADPATH and SHA256STREAM. JOIN uses the low seven count bits for
the selector span. SHA256STREAM uses [its own header and count
rules](WalkExtendedStreamModel.lean).

| Packed family | What the linked scan checks |
| --- | --- |
| [CHAIN](WalkHashSkip.lean) | Four bytes and a selector span, with an extra count byte outside the packed range `80–ef` |
| [PATH](WalkHashSkip.lean) | Four bytes when the first byte has bit 7 set, five otherwise |
| [JOIN_BITS](WalkOperands.lean) | Three bytes |
| [SLICE](WalkSliceScan.lean) | Two or three bytes, including any encoded width |
| [DIGITS](WalkDigits.lean) | Two bytes for tags `62–7f`, three otherwise |
| [REDUCE](WalkReduction.lean) | Two bytes for the packed form. The long form includes a flags byte and signals SUCCESS for reserved modes |
| [VERIFY_EQUAL](WalkEqualScan.lean) | Selector below 128, inline length for tags 128 through 254, or an escaped length of at least 127 |

The [SLICE span](WalkBorrow.lean) requires non-null program data.
The machine masks the returned pointer to zero for null input,
and this helper loads bytes through that pointer. The other base
families require no such premise. The [return check](WalkScanExit.lean)
maps COMPLETE to WALK_MORE and preserves other status codes.

[Literal constants](WalkConstantScan.lean) occupy headers `20–2f`.
A leading `ff` signals SUCCESS immediately. Otherwise the
[literal path](WalkConstantLiteral.lean) calls the policy scanner with
kind zero to read a CompactSize length and skip the payload. A missing
first byte, a malformed length or a truncated payload returns INVALID.

The [unary scanner](WalkUnaryScan.lean) peeks at the selector after
a `d0–df` header. Its [framing proof](WalkUnaryPhysical.lean) separates
the selector ranges before the execution checks apply.

| Selector in hex | Structural result |
| --- | --- |
| `00–2f` | SIGHASH consumes the selector |
| `30–3f` | [SPECSTR](WalkConstantID.lean) consumes the selector. `37` and `3f` signal SUCCESS |
| `40–4f` | [TXGET](WalkExtendedTxPrefix.lean) consumes an index only for indexed fields. `4f` signals SUCCESS |
| `50–ff` | [Unary source](WalkUnarySource.lean) consumes one additional selector when the low nibble is `f` |

On WALK_MORE, [the range proof](WalkOperand.lean) recovers a
valid successor with the same active limit and continuation stack
and a reader over exactly the remaining bytes. For any outcome,
only the 4,016 bytes below the original stack pointer and the
reader position may have changed. The caller supplies live inputs,
a matching scanner state, mapped constants and separation of stack,
reader and read-only data. Failure gives no cursor rollback guarantee.
During execution, the [unary dispatcher](WalkExecAllUnary.lean)
routes register and extended sources to `rs_policy_op`. SIGHASH
enters `rs_base_op`, and TXGET enters `rs_extension`.

## What does the policy scanner prove?

[`policy_scan.run`](PolicyScan.lean) starts at the linked
`scan_policy` and returns to its caller for every selector byte.
The [binding](VerifierPolicy.lean) checks the current link at word
2,038 independently of the walker that calls it.
The [guard and jump table](PolicyEntry.lean) check 47 signed
targets in mapped memory. Larger selectors take the default marker
path. The caller supplies the reader, program and stack mappings,
including separation of the saved registers from the table.

| Selected format | What the scan consumes after the selector |
| --- | --- |
| [Fixed](PolicySkip.lean) | Zero through three bytes |
| [Literal](PolicyLiteral.lean) | One CompactSize length and its payload |
| [Curve](PolicyCurve.lean) | A nonzero width and six integers of that width, or zero and a [CompactSize ID](PolicyCurveID.lean) |
| Marker | No operands |

The [internal format](../RegScript/CSourceReleaseFrame.lean) includes
five word operations. Kinds `2a` and `2b` take zero operands,
`2c` takes one, and `2d` and `2e` take two. The active walker
routes PACKCOMPACT, UNPACK and PACK through family D. A wire
selector of `2c`, `2d` or `2e` after a `b0–bf` header signals SUCCESS.

The [three call sites](WalkPolicyCall.lean) for literals, packed
policy instructions and control effects check the reader and kind arguments, result
branches and stack effects. A packed policy header [reads the
kind](WalkPolicyKind.lean) into stack slot 16. A control effect takes its kind from the header.

[`walk_policy.preflight walk_headers`](WalkPolicyScan.lean) starts
at `rs_walk_step` for packed headers `b0` through `bf`. It checks a missing
selector and [all 256 selector values](WalkPolicySwitch.lean).
A continuing scan returns the exact remaining input and stack.

| Selector in hex | Route before the shared scanner |
| --- | --- |
| `00`, `16`, `17` | [Scalar and program slices](WalkLongScan.lean) borrow four bytes and test minimality |
| `0c`, `b0` through `bf` | [Products](WalkPolicyProduct.lean) skip five or two bytes |
| `32` | [TAPBRANCH](WalkExtendedPolicy.lean) uses `rs_extension` |
| `40` through `a6` | [Bank operations](WalkBankScan.lean) reject destination 15 and check any ID and age |
| `02–0b`, `0d–15`, `18–23`, `25–29`, unassigned selectors from `2c` | Return SUCCESS without reading operands |
| Remaining values | [Reserved markers or shared scanner](WalkPolicyPhysical.lean) |

The caller supplies a non-null program and deque pointer and a
[mapped count and bank table](WalkBankCursor.lean) matching the
directory, protected from stack and cursor writes. A cursor age
reads [two canonical ULEB32s](WalkBankRelative.lean). The selector
must be nonzero and the bank at slot `(selector - 1) / 2` must
match the requested ID. Scan mode passes a null age output, so this
proof needs no mutable age array. It proves framing through the
return to the caller. [Bank execution](WalkExecAllBankStep.lean)
then uses the live ages and bank storage.

[`walk_effect.preflight walk_headers`](WalkEffectScan.lean) covers
the ten packed control headers left after REPEAT, IF, TRIM and the
three batch headers. Header `54` consumes two [packed Schnorr
operands](WalkEffectSchnorr.lean). The [mask and table](WalkEffect.lean)
select the remaining effects and markers. A packed effect gets its selector
from the header, so the [shared frame rule](../RegScript/CSource/Header/EffectFrame.lean)
removes that implicit byte when computing the next PC.

## What does one REPEAT step prove?

[The dispatch](WalkCommon.lean) sends byte `50` to the REPEAT
handler in both scan and execution modes. Both theorems start at
`rs_walk_step` entry and end at the caller's PC.

| Condition | Preflight | Execution |
| --- | --- | --- |
| No work left | No charge | Return INVALID after reading the header |
| Four live loops | Return INVALID before reading the count | Same, after the header debit |
| Count or length missing, or body too long | Return INVALID | Same, after the header debit |
| Empty body | Enter once | Return INVALID |
| Body costs more than the remaining work | Enter once | Return INVALID |
| Otherwise | Enter once | Enter with `last + 1` visits |

The [two byte calls](WalkLoopBytes.lean) and [span check](WalkLoopRead.lean)
preserve partial reads. A valid prefix narrows the active reader
to the body. The [slot stores](WalkLoopStore.lean) save the old
limit, the body's end, outer ordinal, body length and visits left.
A last ordinal of 255 means 256 visits. Execution initializes the
new ordinal to zero and sets the in-loop flag. The [return proof](WalkLoopEnter.lean)
checks the saved registers on the way back to the caller.

* [`walk_repeat.preflight walk_headers`](WalkLoopScan.lean)
  compares the return to `Grammar.step` with the release physical reader.
  A continuing scan returns WALK_MORE and a valid successor state.
* [`walk_repeat.execute walk_headers`](WalkLoopRun.lean) compares
  to `Native.Execute.executionStep` for REPEAT.
  On success it recovers the [live state](WalkLoopResident.lean),
  ordinal flags and [three counters](WalkLoopBudget.lean). The
  total cost is one plus the body length rounded up to units of
  eight bytes. [The second debit](WalkLoopCharge.lean) uses the
  imported C `chargeRepeat` result. Rejection proves the caller's
  INVALID result. The top-level rejection statement leaves the
  discarded machine's memory unspecified.

The caller supplies a matching initial reader and live stack,
a limit below 2³², mapped machine and stack fields, separation and
the applicable table conditions. Execution relates the native work
balance and ordinal to RAM. Registers of the script VM and its
witness payload remain outside this projection.

## What happens at the end of a range?

The [linked continuation proofs](VerifierWalkRanges.lean) start at
`rs_walk_step` with the reader position equal to its length. The first
eleven instructions compare those fields. [Depth zero](WalkEnd.lean)
returns COMPLETE in 24 instructions in either mode. With live frames,
the [stack lookup](WalkStack.lean) uses shifts and a subtraction
to select the last 12-byte frame. A zero visit count identifies IF.
A positive count identifies REPEAT.

| Saved range | Scan | Execution |
| --- | --- | --- |
| IF with an unvisited false arm | Extend the limit to cover it | Restore the parent |
| IF at the resume point | Restore the parent | Restore the parent |
| REPEAT on its last visit | Decrement loop depth and restore the parent | Also restore the enclosing ordinal and in-loop flag |
| REPEAT with more visits | A scan visits the body once | Advance the ordinal and rewind to the start of the body |

Every row that resumes returns WALK_MORE. The [frame pop](WalkResume.lean)
copies the saved resume offset and parent end into the reader and
decrements frame depth. A [back-edge](WalkRewind.lean) increments
the active ordinal modulo 256. Its signed load and word subtraction
recover the unsigned start offset when the body length fits.

* [`walk_continuations.preflight`](WalkPreflight.lean) matches
  `Native.Scan.Grammar.step` for any grammar and valid exhausted
  scan state. It preserves validity and the live frame fields.
  Scan does not require initialized ordinal slots.
* [`walk_continuations.execute` and `.done`](WalkNative.lean)
  match `Native.Execute.executionStep`. The [memory relation](WalkMemory.lean)
  covers the reader position and limit, depths and live frame and
  ordinal arrays. The innermost frame is first in the native list
  and last in memory. A live REPEAT needs a matching ordinal slot.
  Revisiting requires a bounded body ending at the active limit.
  On exit, a saved outer ordinal must agree with any enclosing slot.

This control theorem leaves the VM payload opaque. The
[full-state comparison](WalkExecAllRelease.lean) supplies the live
cell and bank invariants, the call rules and the enclosing driver.

## What does the full BATCH scan theorem establish?

[`batch_scan_total`](VerifierBatch.lean) proves [`Batch.TotalScan`](BatchTotal.lean)
for the release link. Start at the linked `rs_batch_visit` entry with
header `5d`, scan set and continuation clear. Assume the caller frame,
a live reader, [directory fields and definition order](BatchTable.lean),
cursor bindings and mapped memory as specified in the theorem. The
input can be any byte suffix. Literals and bank selectors can mix.

| Release parser result | Status at the saved return PC |
| --- | --- |
| Rejected, including EOF, initial `ff` or a [bad argument](BatchReject.lean) | 0 |
| Nonempty list ending in `ff` | 1 |
| Structural marker, even without a terminator | 2 |

The proof restores the caller's preserved registers. All bytes outside
the frame and cursor remain unchanged. Induction over `records` links
every [continuation](BatchNext.lean) to the same allocation. Each
recursive call consumes at least the ID byte, so parser fuel equal
to the initial unread length suffices.

[`batch_scan_success`](VerifierBatch.lean) additionally proves
[the exact suffix and instruction bound](BatchList.lean) when the
parser returns a list. Allow 36 instructions for entry, 48 per record,
151 per argument and 43 for the final ID and return. These count
RV64 instructions, independently of RegScript execution charges.

## Trust boundary

[check.py](check.py) reads the pinned
[generated Lean model](https://github.com/opencompl/sail-riscv-lean/tree/11d8fa212a60c05dcc9fe5db925dd4d06dad65b5)
and its [Sail runtime](https://github.com/rems-project/lean-sail/tree/079463134b9c50450b8393e1566a09fc492a34d9)
directly from Git objects. For the operation checks, the script selects
thirteen whole `execute_*` declarations from the large `InstsEnd.lean` module
verbatim and retains their namespace opens. It also takes the thirteen
matching dispatcher arms from `execute`. The restricted dispatcher
rejects every other constructor. A second dispatcher adds the two whole
LOAD and STORE handlers and their matching arms, falling back to the
first dispatcher for all other instructions. In this second slice the
names `vmem_read` and `vmem_write` resolve to our flat memory interface.
The checker narrows the upstream imports to the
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
fetch, traps and virtual memory remain outside the model. The public
executions require the checked image, mapped memory and the stated
contracts for allocation and callbacks. Running hardware must
implement those semantics.
