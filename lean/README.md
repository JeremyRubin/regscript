# Proving RegScript spending policies in Lean 4

## Find the proof you want to check

| Purpose | Entry point |
| --- | --- |
| Main results | [Headline](RegScript/Headline.lean) and [RV64](HeadlineRV64.lean) state the main comparisons. The [proof map](RegScript/README.md) links each to its proof. |
| Release | [RegScript.Release](RegScript/Release.lean) is the default Lake target. [CheckActive](CheckActive.lean) also checks the [symbolic spend](RegScript/Nano/Symbolic/Spend.lean) against public execution. |
| RV64 execution | [Build Sail separately](#checking-the-linked-rv64-helpers) and check the [linked image](CheckSailImage.lean), [pooled](CheckSailRelease.lean) and [standalone](CheckSailStandalone.lean) returns against this checkout's release. |
| Development | [Lake](lakefile.toml) lists the executables and optional libraries. [Additional roots](proof-roots.toml) separate the tools, experiments and historical examples. |

Run `python3 -B check_graph.py` from this directory to count the local
modules reached by each group. The first column counts a shared module
only once, starting with the release. Reachability measures which source
files participate in a build. It says nothing about how much behavior
the theorems cover. The check rejects missing imports, cycles and files
outside every group. Sail validates its own dependencies separately.

Add `--build` to compile every declared Lake library and executable plus
the article's timed hashlock. CI runs this check. The earlier funding,
policy dispatch, scan and patched lookback comparisons depend on old
C sources. Use the [historical checkout](#reproduce-the-previous-complete-c-source-theorem)
for those comparisons.

## Extended instructions

[ReleaseHost.execute](RegScript/ReleaseSpend.lean) runs the
[active instruction set](../register-script-introspection.md#verification)
with the authenticated transaction and input paths. The default
`RegScript.Release` target includes the [reader and evaluator](RegScript/Extensions/Instructions.lean),
[generated C handlers](RegScript/Extensions/Source.lean) and
[bank helper checks](RegScript/Extensions/BankSource.lean).
See the [proof boundaries](PROOF_TRUST.md#extended-instructions) and
[current RV64 replay](sail/README.md#extended-verifier).

## Coverage of the current release

The active proofs compare the same `0xda` instructions used by
[`ReleaseHost.execute`](RegScript/ReleaseSpend.lean). Start with the
result you need.

| Result | Proof |
| --- | --- |
| Resident verdict, balance and five counters | [`Headline.base_active`](RegScript/ActiveBase.lean) compares Base with authenticated public execution after checking admission. [`NanoBase.active_eq`](RegScript/Nano/Verifier.lean) compares integrated Nano with Base for any shared resident decoder. |
| Scheduled execution | [`Scheduled.active_resident`](RegScript/ScheduledActive.lean) connects the two modes on resident inputs. [`activeRun_success`](RegScript/ExecutionActive.lean) projects successful scheduled reads to ordinary execution. |
| Physical C source model | [`Public.active_resident` and `Public.active_scheduled`](RegScript/CSource/Public/Active.lean) compare the published results with Base and the scheduled verifier under the workspace and host contracts. |
| Linked RV64 execution | [`rv64_model` and `rv64_source`](HeadlineRV64.lean) compare a selected input with `Scheduled.active` and the active physical C model. [The public ABI](PROOF_TRUST.md#public-verifier-execution) specifies the caller's memory, services and authenticated paths. |
| Whole transactions | [`Public.active_transaction`](RegScript/CSource/Public/ActivePool.lean) compares admission, path lookup and ordered verification with [`Scheduled.activeTransaction`](RegScript/ScheduledActivePool.lean). |
| Scalar witness receipt | [Public pins](RegScript/Nano/Raw/ActivePlan.lean) specialize a program for the stream. [Packed execution](RegScript/Nano/Raw/Packed.lean) proves the same 161-bit result. |
| Symbolic witness acceptance | [`Spend.rows_eq`](RegScript/Nano/Symbolic/Spend.lean) compares the compiled predicate with public execution for an authenticated envelope and the same input paths. |

The [active physical model](RegScript/CSource/Physical/README.md)
executes the driver stack for preflight and execution. The proof
covers calls, repeats, batch slots and early exits. The [linked RV64
proofs](sail/README.md#which-image-is-checked) use the same active
reader and instruction effects. The [signed fixture checks](#replay-current-spend-fixtures)
also distinguish ordinary completion from structural SUCCESS.

The [Base interpreter](RegScript/ReleaseInterpreter.lean) creates an implicit
1,000-cell queue when the directory declares no memory. Up to 255
cursor ages live in a separate workspace. They start at zero, use no
arena space and incur no initialization ticks.

The [call checks](RegScript/ReleaseCalls.lean) cover alias signatures,
descending calls, register restoration and the loop context inherited
by each record. The [replay proof](RegScript/ReleaseBatch.lean)
compares execution of the decoded records with streaming the original
bytes again, using the same cursor, memory and call services.
The [budget proof](RegScript/ReleaseRemaining.lean) covers nested calls.
The [directory preflight proof](RegScript/CSource/Directory/Preflight.lean)
checks the order of body scans and the remaining budget. The
[cursor storage proof](RegScript/CSource/Directory/CursorStorage.lean)
establishes separate limits for age storage and memory slots.

The [physical replay](RegScript/CSource/Batch/Walk.lean) checks that
the scanner and execution use the same cursor bindings and argument
registers. The [allocation proof](RegScript/CSource/Directory/Bounds.lean)
bounds the bank request separately from the workspace ages. The
[default queue](RegScript/CSourceDeclaredWorkspace.lean) keeps its
length words in the workspace.

Integrated Nano uses a [compiled reader](RegScript/Nano/Program/ActiveScan.lean)
for main and stored routines, a [token walk](RegScript/Nano/Control/Control.lean)
for execution and [instruction services](RegScript/Nano/Bank/ActiveEffects.lean)
for the extended operations. [Preflight](RegScript/ActiveScan.lean)
distinguishes malformed frames, structural SUCCESS and ordinary code
before execution. An empty main and a marker can have identical counters.

Run the following checks from `lean/` to rebuild and replay the release.

```sh
lake exe generate_c --check
lake build RegScript.Release RegScript.Nano.Symbolic.Checks RegScript.Nano.Raw.ActiveChecks
lake env lean -DwarningAsError=true CheckActive.lean
lake env leanchecker --fresh RegScript.Release
python3 -B -u check_source_changes.py
```

The [reduction checks](RegScript/Verifier/Reduction.lean) recover the
nine generated functions from Clang for both supported word ABIs.
The [arithmetic proof](RegScript/ReleaseReduction.lean) bounds every
prefix at the width of its accumulator. Compiler vectorization remains
outside the source proof.

The [proof review guide](PROOF_TRUST.md) traces the dependencies on
Clang, handwritten semantics and host services. It shows which C
helpers come from Lean and which still have handwritten models.

### Reviewing the release

1. Start with the [active entry theorems](RegScript/CSource/Public/Active.lean).
   Read their hypotheses alongside the [workspace and host requirements](#what-the-proof-assumes).
   The [earlier entry proofs](RegScript/CSource/Public/Release.lean)
   also check which source lemmas each theorem body uses.
   See [discarded loads](PROOF_TRUST.md#can-a-discarded-load-still-fault)
   for the distinction between the static checks over every imported
   declaration and the memory services checked during execution.
   [Operation coverage](PROOF_TRUST.md#which-source-operations-does-the-checked-evaluator-cover)
   explains what every returning checked call proves and where an
   all-input correspondence with the specialized models remains open.
   [Placement independence](PROOF_TRUST.md#does-changing-addresses-change-the-result)
   covers witness addresses, bank allocation choices and the four
   pointer comparison or difference expressions in the imported C.
2. Pick one operation and trace it in both directions. The example below
   follows a single function. [Batch replay](PROOF_TRUST.md#why-can-a-batch-safely-replay-its-payload)
   shows how the directory, scanner and execution services interact. Look for
   both a tree equality and a theorem about execution on inputs.
3. For an encoded witness, follow the [decoder entry points](RegScript/ZstdABI.lean)
   into the [scheduled source proof](RegScript/CSource/Public/Active.lean)
   and [transaction accounting](RegScript/ScheduledActivePool.lean).
   Check which authentication and page reads the host supplies.
4. [Rebuild and replay the proofs](#checking-the-release-proofs) and run
   the mutation tests. The [linked RV64 proofs](#finding-the-rv64-proofs)
   cover the four compact decoder entry points and both verifier
   entries. Review the [host boundaries](PROOF_TRUST.md#public-verifier-execution)
   separately, including the transaction callback and page-read checks.

### Following a C function through Lean

For a generated function, start with the [production file index](PROOF_TRUST.md#resident-verifier).
For example, follow `walk_header` through these files.

| Question | Where to look |
| --- | --- |
| Which statements should run? | [`Verifier/Programs/Walk.lean`](RegScript/Verifier/Programs/Walk.lean) defines `walkHeader` using the [shared language](RegScript/Verifier/IR.lean). |
| Which C gets compiled? | The [printer](RegScript/Verifier/Printer.lean) writes [`verify.c`](../interpreter/verify.c). |
| Did Clang see the same operations and types? | [`Verifier/Source/Walk.lean`](RegScript/Verifier/Source/Walk.lean) compares Clang's output with an [independent projection](RegScript/Verifier/Trees.lean). |
| Did we recover the same Lean program? | [`Verifier/Recovery.lean`](RegScript/Verifier/Recovery.lean) checks the [imported records](RegScript/Verifier/Imports.lean), including the storage class and name, against the normalized programs. [Specialized helpers](RegScript/Verifier/Helpers.lean) and the [decoder](RegScript/Zstd/Recovery.lean) compare projected trees. |
| Does the kernel run the same parser as the importer? | [All release declarations](RegScript/CSource/Clang/Release.lean), [verifier functions in order](RegScript/Verifier/Parsing.lean) and [31 decoder functions plus the portable alternative](RegScript/Zstd/Parser.lean). |
| Which branches were recovered? | [`Header/Arms.lean`](RegScript/CSource/Header/Arms.lean) splits the typed body. [`Header/Program.lean`](RegScript/CSource/Header/Program.lean) checks that the entry selected by name yields the same branches. |
| How do those operations behave? | Compare [operand reads](RegScript/CSourceReleaseHeader.lean) and [execution](RegScript/CSource/ExecRange/Dispatch.lean) with the independent [frame](RegScript/ReleaseControl.lean) and [replay](RegScript/ReleaseReplay.lean) models. |

To see why the last step matters, follow [the policy scanner](PROOF_TRUST.md#how-does-the-policy-scanner-know-where-to-resume).
With a width of two, `LOADCURVE` consumes twelve payload bytes.
The [mutation test](check_source_changes.py) changes the multiplier
in the generator from six to five. The new C still round trips.
The [path proof](RegScript/CSource/Header/PolicyPaths.lean) fails
because the scanner would resume two bytes early.

### Finding the verifier source proofs

Start at [the active public observations](RegScript/CSource/Public/Active.lean)
and follow the [source proof guide](PROOF_TRUST.md#what-runs-directly-from-the-imported-verifier).
The [handler inventory](PROOF_TRUST.md#which-release-handlers-still-use-printed-c)
explains which imports use Clang's JSON and where to review the
handwritten interpretation. The following paths are relative to
`RegScript/CSource/`.

| Directory | What to review |
| --- | --- |
| Active verifier | [Reader](RegScript/CSource/Physical/ActiveReader.lean), [three preflight outcomes](RegScript/CSource/Physical/ActiveScan.lean), [native stack walk](RegScript/CSource/Physical/ActiveWalk.lean), [state and effects](RegScript/CSource/Physical/ActiveEngine.lean) and [handler proofs](RegScript/CSource/Physical/README.md) |
| `Clang/` | [Declarations](RegScript/CSource/Clang/Declarations.lean), [typed reader](RegScript/CSource/Clang/Verifier.lean), [checked imports](RegScript/CSource/Clang/Import.lean) and [normalization](RegScript/CSource/Clang/Canonical.lean) |
| `Clang/` inverse checks | [Whole-tree reconstruction](RegScript/CSource/Clang/Inverse.lean) and [ABI-dependent handlers](RegScript/CSource/Clang/WordHandler.lean) |
| `Clang/` parser proofs | [Tag decoding](RegScript/CSource/Clang/Tags.lean), [decimal literals](RegScript/CSource/Clang/Integer.lean), [one function](RegScript/CSource/Clang/Check.lean), [whole tables](RegScript/CSource/Clang/Table.lean) and [release inventory](RegScript/CSource/Clang/Release.lean) |
| `Fault/` | [Clang operation inventory](RegScript/CSource/Fault/Inventory.lean), [checked calls](RegScript/CSource/Fault/Execute.lean), [entry and nested call coverage](RegScript/CSource/Fault/Release.lean) and [reader agreement](RegScript/CSource/Fault/Readers.lean) |
| Verifier units | [Walk and routines](RegScript/CSource/Walk/Parser.lean), [batches](RegScript/CSource/Batch/Parser.lean), [memory](RegScript/CSource/Memory/Imports.lean), [banks and stack](RegScript/CSource/Memory/Parser.lean), [policy](RegScript/CSource/Policy/Parser.lean), [workspace](RegScript/CSource/Workspace/Parser.lean), [values](RegScript/CSource/Value/Parser.lean) and [hashing](RegScript/CSource/Hash/Parser.lean) |
| `Dispatch/` | [Name table](RegScript/CSource/Dispatch/Table.lean), [declaration selection](RegScript/CSource/Dispatch/Resolution.lean), [lookup](RegScript/CSource/Dispatch/Lookup.lean), [generator correspondence](RegScript/CSource/Dispatch/Generator.lean), [reader agreement](RegScript/CSource/Dispatch/Agreement.lean), [switch recovery](RegScript/CSource/Dispatch/Switch.lean), [base and hash](RegScript/CSource/Dispatch/Base.lean) and [policy](RegScript/CSource/Dispatch/Policy.lean) |
| `Workspace/` | [Five recovered functions](RegScript/CSource/Workspace/Recover.lean), [constructor](RegScript/CSource/Workspace/Allocation.lean), [payload bounds](RegScript/CSource/Workspace/Resident.lean), [register separation](RegScript/CSource/Workspace/Registers.lean), [bank error store](RegScript/CSource/Workspace/BankError.lean), [cleanup](RegScript/CSource/Workspace/Finish.lean) and [one-call lifetime](RegScript/CSource/Workspace/Lifetime.lean) |
| `Physical/` | [Registers](RegScript/CSource/Physical/Registers.lean), [machine effects](RegScript/CSource/Physical/Effects.lean), [interpreter](RegScript/CSource/Physical/Interpreter.lean), [entry](RegScript/CSource/Physical/Body.lean), [allocation failure](RegScript/CSource/Physical/Demand.lean) and [accounting](RegScript/CSource/Physical/Accounting.lean) |
| `Physical/` bank reads | [Shared block](RegScript/CSource/Physical/Arena.lean), [native slot](RegScript/CSource/Physical/Slot.lean), [peek and pop](RegScript/CSource/Physical/Read.lean), [group capture](RegScript/CSource/Physical/Capture.lean) and [segment assembly](RegScript/CSource/Physical/Segments.lean) |
| `Physical/` bank writes | [Header and copy](RegScript/CSource/Physical/Store.lean), [push and replacement](RegScript/CSource/Physical/Publish.lean), [whole block](RegScript/CSource/Physical/Footprint.lean), [bank inputs](RegScript/CSource/Physical/Direct.lean) and [register separation](RegScript/CSource/Physical/Borrow.lean) |
| `Physical/` operands | [Selector](RegScript/CSource/Physical/Source.lean), [borrowed values](RegScript/CSource/Physical/Value.lean), [destinations](RegScript/CSource/Physical/Write.lean) and [MOVE](RegScript/CSource/Physical/Forward.lean) |
| `Physical/` value loops | [Delayed loads](RegScript/CSource/Physical/Consume.lean), [DIGITS](RegScript/CSource/Physical/Digits.lean), [SLICE](RegScript/CSource/Physical/Slice.lean) and [REDUCE](RegScript/CSource/Physical/Reduction.lean) |
| `Physical/` comparisons | [Two-input retention](RegScript/CSource/Physical/Pair.lean), [VERIFY_EQUAL](RegScript/CSource/Physical/Compare.lean) and [EQUAL](PROOF_TRUST.md#can-equal-compare-bytes-after-the-first-input-goes-stale) |
| `Physical/` SIGHASH | [Digest array](RegScript/CSource/Physical/Digests.lean), [register and bank copies](RegScript/CSource/Physical/DigestCopy.lean) and [opcode execution](RegScript/CSource/Physical/Sighash.lean) |
| `Physical/` saved spans | [Read effects](RegScript/CSource/Physical/Preserve.lean), [prefix segments](RegScript/CSource/Physical/Segments.lean), [saved or computed result](RegScript/CSource/Physical/Result.lean), [CHAIN inputs](RegScript/CSource/Physical/ActiveChain.lean), [rounds](RegScript/CSource/Physical/ChainTail.lean) and [PATH](RegScript/CSource/Physical/Path.lean) |
| `Physical/` register transfers | [Borrowed input](RegScript/CSource/Physical/Input.lean), [register to bank](RegScript/CSource/Physical/ToBank.lean), [bank to register](RegScript/CSource/Physical/FromBank.lean), [cell writer](RegScript/CSource/Physical/Receive.lean) and [direct vs staged writes](RegScript/CSource/Physical/Transfer.lean) |
| `Public/` | [Entry lookup](RegScript/CSource/Public/Code.lean), [wrapper execution](RegScript/CSource/Public/Entries.lean) and [the call into `verify_input`](RegScript/CSource/Public/Input.lean), [host observations](RegScript/CSource/Public/Observation.lean) and [theorem audit](RegScript/CSource/Public/Release.lean) |
| `Public/` workspace | [Physical call and cleanup](RegScript/CSource/Public/Respond.lean), [early exits](RegScript/CSource/Public/Failure.lean), [both public APIs](RegScript/CSource/Public/Resident.lean), [authentication and publication](RegScript/CSource/Public/Presentation.lean) and [transaction inputs](RegScript/CSource/Public/Transaction.lean) |
| `Public/` transactions | [Ordered execution](RegScript/CSource/Public/Pool.lean) and [reservation through destruction](RegScript/CSource/Public/Settlement.lean) |
| `Witness/` | [Sizing](RegScript/CSource/Witness/Start.lean), [leaf checks and authentication](RegScript/CSource/Witness/Authenticate.lean) |
| `Declared/` | [Funding and deque arguments](RegScript/CSource/Declared/Run.lean), [result stores and return](RegScript/CSource/Declared/Return.lean) |
| `Verifier/` | [Linked image](RegScript/RV/Verifier/Code.lean), [entry gates](RegScript/RV/Verifier/Entry.lean), [packed ID decision](RegScript/RV/Verifier/BatchId.lean) and [Sail execution](sail/README.md) |
| `Reserve/` | [Transaction input checks and settlement](RegScript/CSource/Reserve/Entry.lean), [standalone call](RegScript/CSource/Reserve/Single.lean), [authenticated records](RegScript/CSource/Reserve/Transaction.lean) |
| `Directory/` | [Header reader](RegScript/CSource/Directory/Reader.lean), [bank table](RegScript/CSource/Directory/BankTable.lean), [placement](RegScript/CSource/Directory/Placement.lean), [routine lengths](RegScript/CSource/Directory/Lengths.lean) and [alias copies](RegScript/CSource/Directory/Definitions.lean) |
| `Directory/` wrapper | [Call arguments](RegScript/CSource/Directory/Start.lean), [recovered plan](RegScript/CSource/Directory/Plan.lean), [walk decisions](RegScript/CSource/Directory/Control.lean), [storage choices](RegScript/CSource/Directory/Storage.lean) and [arithmetic bounds](RegScript/CSource/Directory/Bounds.lean) |
| `Walk/` | [Selection by name](RegScript/CSource/Walk/Code.lean), [initialization and loop](RegScript/CSource/Walk/Driver.lean), [step decoder](RegScript/CSource/Walk/Step.lean), [evaluator](RegScript/CSource/Walk/Evaluation.lean) and [repeat helper](RegScript/CSource/Walk/Repeat.lean) |
| `Walk/Repeat/` | [Typed memory](RegScript/CSource/Walk/Repeat/Memory.lean), [statement execution](RegScript/CSource/Walk/Repeat/IR.lean) and [caller slots](RegScript/CSource/Walk/RepeatSlots.lean) |
| `Walk/` round trip | [Statement grouping](RegScript/CSource/Walk/Sequencing.lean), [reader inverse](RegScript/CSource/Walk/Inverse.lean) and [execution under regrouping](RegScript/CSource/Walk/Evaluation.lean) |
| `Walk/` routines | [Selection by name](RegScript/CSource/Walk/RoutineCode.lean), [scan](RegScript/CSource/Walk/Measure.lean), [depth accounting](RegScript/CSource/Walk/Depth.lean), [call guards](RegScript/CSource/Walk/Call.lean) and [execution](RegScript/CSource/Walk/Invoke.lean) |
| `Header/` | [Typed body](RegScript/CSource/Header/Arms.lean), [joint decoder](RegScript/CSource/Header/Program.lean), [marker expression](RegScript/CSource/Header/Operands.lean), [dispatch](RegScript/CSource/Header/Dispatch.lean) and [control frames](RegScript/CSource/Header/Control.lean) |
| `Header/` calls and returns | [Typed arguments](RegScript/CSource/Header/Calls.lean), [return expressions](RegScript/CSource/Header/Outcome.lean), [ordinary scans](RegScript/CSource/Header/Results.lean), [execution arguments](RegScript/CSource/Header/Execution.lean) and [declared helper results](RegScript/CSource/Header/Completion.lean) |
| `Header/` base scanner | [Lookup by name](RegScript/CSource/Header/BaseSelection.lean), [base switch](RegScript/CSource/Header/BaseSwitch.lean), [vector reads](RegScript/CSource/Header/BaseRead.lean) and [cursor agreement](RegScript/CSourceScanBase.lean) |
| `Header/` policy scanner | [Guard predicates](RegScript/CSource/Header/Predicates.lean), [Clang switch](RegScript/CSource/Header/PolicySwitch.lean), [expression and statement evaluation](RegScript/CSource/Header/PolicyEval.lean), [symbolic paths](RegScript/CSource/Header/PolicyPaths.lean) and [live cursor agreement](RegScript/CSource/Header/PolicyAgreement.lean) |
| `Site/` | [Cache selection](RegScript/CSource/Site/Cache.lean) and [position semantics](PROOF_TRUST.md#where-does-the-signing-position-come-from) |
| `Header/` bank scanner | [Destination and return status](RegScript/CSource/Header/Bank.lean), [ID and age predicates](RegScript/CSource/Header/BankRead.lean) and [reader agreement](RegScript/CSourceBankScan.lean) |
| `Header/` declared instructions | [Direct calls](RegScript/CSource/Header/Invoke.lean), [batches](RegScript/CSource/Header/Batch.lean) and [reserved policy bytes](RegScript/CSource/Header/Stack.lean) |
| `ExecRange/` | [Admission and routine bounds](RegScript/ReleaseControl/Admission.lean), [dispatch](RegScript/CSource/ExecRange/Dispatch.lean), [execution step](RegScript/CSource/ExecRange/Step.lean), [live headers](RegScript/CSource/ExecRange/Header.lean), [branches](RegScript/CSource/ExecRange/Branch.lean), [repeats](RegScript/CSource/ExecRange/Repeat.lean) and [range induction](RegScript/CSource/ExecRange/Run.lean) |
| `ExecRange/` callers | [Routine and main traces](RegScript/CSource/ExecRange/Invocation.lean), [returned states](RegScript/CSource/ExecRange/Declared.lean) and [interpreter comparison](RegScript/CSource/ExecRange/Projection.lean) |
| `Batch/` | [Named imports](RegScript/CSource/Batch/Code.lean), [projection proofs](RegScript/CSource/Batch/Projection.lean), [joint decoder](RegScript/CSource/Batch/Decode.lean), [frame and argument reads](RegScript/CSource/Batch/Read.lean), [record scan](RegScript/CSource/Batch/Scan.lean) and [execution after admission](RegScript/CSource/Batch/Execution.lean) |
| `Batch/` storage | [Directory cursor count](RegScript/CSource/Batch/Peak.lean), [scan result](RegScript/CSource/Batch/Preflight.lean), [workspace](RegScript/CSource/Batch/Memory.lean), [exact request](RegScript/CSource/Batch/Request.lean), [allocation bounds](RegScript/CSource/Directory/Bounds.lean) and [cleanup](RegScript/CSource/Batch/Release.lean) |
| `Batch/` execution | [Second pass capacity](RegScript/CSource/Batch/Capacity.lean), [bounded walk](RegScript/CSource/Batch/Walk.lean), [replay](RegScript/CSource/Batch/Replay.lean), [cursor bounds](RegScript/CSource/Batch/Footprint.lean), [live memory](RegScript/CSource/Physical/Shared.lean) and [combined replay](RegScript/CSource/Batch/Shared.lean) |
| `Batch/` arguments | [Age arithmetic](RegScript/CSource/Batch/Age.lean), [saved pointer](RegScript/CSource/Batch/Borrow.lean), [register limit](RegScript/CSource/Batch/Destination.lean), [debit and write](RegScript/CSource/Batch/Transfer.lean) and [instruction services](RegScript/CSource/Batch/Services.lean) |
| `Bank/` instructions | [Typed switch and age reader](RegScript/CSource/Bank/Decode.lean), [operand agreement](RegScript/CSource/Bank/Framing.lean), [age arithmetic](RegScript/CSource/Bank/Age.lean), [selector and debit](RegScript/CSource/Bank/Read.lean), [early rejection](RegScript/CSource/Bank/Write.lean) |
| `Bank/` storage | [Index and offset](RegScript/CSource/Bank/Address.lean), [slot bounds](RegScript/CSource/Bank/Span.lean), [length and payload](RegScript/CSource/Bank/Codec.lean), [ring operations](RegScript/CSource/Bank/Ring.lean) |
| `Bank/` allocation | [Descriptor bounds](RegScript/CSource/Bank/Extent.lean) and [native slot and payload bounds](RegScript/CSource/Bank/Backing.lean) |
| `Memory/` cursors | [Statement order](RegScript/CSource/Memory/Cursor.lean), [Clang execution](RegScript/CSource/Memory/CursorIR.lean), [agreement with cursor operations](RegScript/CSource/Memory/CursorProof.lean) and [live reads](RegScript/CSourceReaderCore.lean) |
| `Memory/` ULEB32 | [Reader inverse](RegScript/CSource/Memory/Uleb.lean), [Clang loop](RegScript/CSource/Memory/UlebIR.lean), [parser agreement](RegScript/CSource/Memory/UlebProof.lean), [32-bit arithmetic](RegScript/CSource/Memory/UlebWidth.lean) and [cursor and output](RegScript/CSource/Memory/UlebCursor.lean) |
| `Memory/` CompactSize | [Reader inverse](RegScript/CSource/Memory/Compact.lean), [three C type layouts](RegScript/CSource/Memory/CompactIR.lean), [64-bit loop](RegScript/CSource/Memory/CompactRun.lean), [cursor and output](RegScript/CSource/Memory/CompactCursor.lean), [literal bounds](RegScript/CSource/Memory/Literal.lean) and [checked length cast](RegScript/CSource/Memory/LiteralIR.lean) |
| `Memory/` fields | [Input spans](RegScript/CSource/Memory/Input.lean), [borrowed bytes](RegScript/CSource/Memory/Payload.lean) and [successive field reads](RegScript/CSource/Memory/Fields.lean) |
| `Memory/` access | [Selector tables](RegScript/CSource/Memory/Source.lean), [operand read](RegScript/CSource/Memory/Operand.lean), [value length](RegScript/CSource/Memory/OperandSize.lean), [destinations](RegScript/CSource/Memory/Write.lean), [cell transfers](RegScript/CSource/Memory/Cells.lean) and [signature site writes](RegScript/CSource/Memory/Site.lean) |
| `Memory/` segments | [Loop and append](RegScript/CSource/Memory/Segments.lean), [array and slot bounds](RegScript/CSource/Memory/Bounds.lean), [physical span sizes](RegScript/CSource/Memory/SegmentSize.lean), [consumed bytes and exact charges](RegScript/CSource/Memory/Consumption.lean) |
| `Frame/` | [Repeat visits and ordinal stores](RegScript/CSource/Frame/Repeat.lean), [IF bounds, condition and selected range](RegScript/CSource/Frame/Branch.lean), [early depth checks](RegScript/CSource/Frame/Admission.lean) |
| `Frame/` execution | [Repeat stores](RegScript/CSource/Frame/RepeatIR.lean), [branch expressions](RegScript/CSource/Frame/BranchIR.lean) and [both word ABIs](RegScript/CSource/Frame/BranchProof.lean) |
| `Value/` recovery | [Literals and shifts](RegScript/CSource/Value/Inverse.lean), [kernel parser checks](RegScript/CSource/Value/Parser.lean) and [reader agreement](RegScript/CSource/Value/Agreement.lean) |
| `Value/` integer readers | [Loop interpreter](RegScript/CSource/Value/ReadLoop.lean), [both execution proofs](RegScript/CSource/Value/ReadProgram.lean) and [caller guarantees](PROOF_TRUST.md#what-happens-when-an-integer-is-too-wide) |
| `Value/` integer writers | [Descending stores](RegScript/CSource/Value/WriteLoop.lean), [both execution proofs](RegScript/CSource/Value/WriteProgram.lean) and [buffer guarantees](PROOF_TRUST.md#can-the-integer-writers-overwrite-neighboring-bytes) |
| `Value/` bits | [Word reads](RegScript/CSource/Value/Read.lean) and [writes](RegScript/CSource/Value/Write.lean), [field access](RegScript/CSource/Value/Field.lean), [DIGITS](RegScript/CSource/Value/Digits.lean), [SLICE](RegScript/CSource/Value/Slice.lean) and [JOIN_BITS](RegScript/CSource/Value/JoinBits.lean) |
| `Value/` operations | [Segment copies](RegScript/CSource/Value/Join.lean), [byte reductions](RegScript/ReleaseReduction.lean), [comparisons](RegScript/CSource/Value/Compare.lean), [SIGHASH decoder](RegScript/CSource/Value/Sighash.lean), [inverse](RegScript/CSource/Value/SighashRecovery.lean) and [signature hash cache](RegScript/CSource/Value/Cache.lean) |
| `Hash/` recovery | [Shared fields](RegScript/Verifier/Programs/HashSpec.lean), [kernel parser checks](RegScript/CSource/Hash/Parser.lean), [reader agreement](RegScript/CSource/Hash/Agreement.lean) and [reconstruction guide](PROOF_TRUST.md#how-much-of-a-hash-handler-can-the-reader-reconstruct) |
| `Hash/` helpers | [Counted loops](RegScript/CSource/Memory/Counted.lean), [span length](RegScript/CSource/Hash/Length.lean), [physical measurement](RegScript/CSource/Physical/Measured.lean), [digest provider](RegScript/CSource/Hash/Digest.lean) and [shared counter stores](RegScript/CSource/Hash/Scratch.lean) |
| `Hash/` vectors | [Length and cost](RegScript/CSource/Hash/Vector.lean), [instruction decoder](RegScript/CSource/Hash/VectorCode.lean) and [physical execution](RegScript/CSource/Physical/Vector.lean) |
| `Hash/` chains | [Admission](RegScript/CSource/Hash/Chain.lean), [call selection and host contract](RegScript/CSource/Hash/ChainCall.lean), [loop decoder](RegScript/CSource/Hash/Rounds.lean), [scratch buffers](RegScript/CSource/Hash/Portable.lean) and [loop proof](RegScript/CSource/Hash/ChainLoop.lean) |
| `Hash/` paths | [Input checks](RegScript/CSource/Hash/PathInput.lean), [digest loop](RegScript/CSource/Hash/Path.lean), [index and sibling bounds](RegScript/CSource/Hash/PathBounds.lean) and [round proof](RegScript/CSource/Hash/PathRounds.lean) |
| `Hash/` path execution | [Selected program](RegScript/CSource/Hash/PathCode.lean), [scratch bytes](RegScript/CSource/Hash/PathBuffers.lean), [single step](RegScript/CSource/Hash/PathStep.lean), [whole loop](RegScript/CSource/Hash/PathLoop.lean) and [physical result](RegScript/CSource/Physical/Path.lean) |
| `Hash/` semantics | [Digest and chain algorithms](RegScript/CSource/Hash/Algorithms.lean) and [proof guide](PROOF_TRUST.md#what-do-hash-and-chain-read) |
| `Policy/` recovery | [Shared fields](RegScript/Verifier/Programs/PolicySpec.lean), [sixteen lookup proofs](RegScript/CSource/Policy/Agreement.lean) and [proof guide](PROOF_TRUST.md#how-are-policy-operations-checked) |
| `Policy/` | [Truth](RegScript/CSource/Policy/Truth.lean), [byte operations](RegScript/CSource/Policy/Bytes.lean) and [timelocks](RegScript/CSource/Policy/Timelock.lean) |
| `Policy/` switch | [Routes and signatures](RegScript/CSource/Dispatch/Policy.lean), [inline charges and conditions](RegScript/CSource/Policy/Inline.lean) and [execution](RegScript/CSource/Physical/Policy.lean) |
| `Policy/` words | [Signed input](RegScript/CSource/Policy/Number.lean), [signed output](RegScript/CSource/Policy/Encode.lean), [CompactSize](RegScript/CSource/Policy/Compact.lean) and [conversion switch](RegScript/CSource/Policy/Boundary.lean) |
| `Policy/` word execution | [Unsigned recovery](RegScript/CSource/Policy/Unsigned.lean), [byte traversal](RegScript/CSource/Policy/WordBytes.lean) and [conversions](RegScript/CSource/Policy/Conversions.lean) |
| `Policy/` arithmetic | [Parsed inputs](RegScript/CSource/Policy/Code.lean) and [arithmetic interpreter](RegScript/CSource/Policy/Arithmetic.lean) |
| `Policy/` callbacks | [Descriptor construction](RegScript/CSource/Policy/Load.lean), [signature arguments and prices](RegScript/CSource/Policy/Schnorr.lean) and [host contract](RegScript/CSourceCurves.lean) |
| `Charge/` | [Tree decoder](RegScript/CSource/Charge/Decode.lean), [round trips](RegScript/CSource/Charge/RoundTrip.lean), [counter updates](RegScript/CSourceCharge.lean) and [policy charges](RegScript/CSource/Policy/Work.lean) |
| `Charge/` hash pricing | [Clang reader](RegScript/CSource/Charge/Price.lean), [argument order](RegScript/CSourceCompute.lean), [word interpreter](RegScript/CSource/Charge/Arithmetic.lean), [intermediate bounds](RegScript/CSource/Charge/PriceBounds.lean), [calls](RegScript/CSource/Charge/Hash.lean), [receipts](RegScript/CSource/Charge/Receipt.lean) and [PATH pricing before the size check](RegScript/CSource/Charge/Path.lean) |

The [walk proof guide](PROOF_TRUST.md#what-happens-at-a-frame-boundary)
follows one frame through the imported code and the release model.
The [memory guide](PROOF_TRUST.md#what-does-a-segment-read-consume)
works through a four-byte example and explains why `used == 64`
is a sufficient check.
The [bank guide](PROOF_TRUST.md#how-does-a-bank-write-reach-a-byte-range)
follows an overwrite from the age selector to the destination bytes.
The [value and hash guide](PROOF_TRUST.md#how-do-value-and-hash-operations-reach-execution)
traces the decoded operands to their uses in ordinary execution.
The [policy guide](PROOF_TRUST.md#how-are-policy-operations-checked)
connects the eight handlers to the buffer bounds and host calls.

For the compact decoder, start with the [interface](RegScript/ZstdSource.lean)
and [record layouts](RegScript/ZstdLayout.lean). For admission, follow
[`z16_size`](RegScript/Zstd/Prefix/Size.lean) through the [prefix
reader](RegScript/Zstd/Prefix/Read.lean) to the [little-endian loads](RegScript/Zstd/Prefix/Little.lean)
and [schedule checks](RegScript/Zstd/Prefix/Tape.lean). The [size query
guide](PROOF_TRUST.md#can-a-failed-size-query-write-to-the-caller)
explains which outputs are observable on failure.

For payload decoding, follow the [initializer reader](RegScript/Zstd/Tables.lean) to the [sequence
proofs](RegScript/ZstdSequences.lean). The [FSE guide](PROOF_TRUST.md#how-does-an-fse-header-become-a-table)
connects the [header reader](RegScript/Zstd/Header/Table.lean) to the
[table builder](RegScript/Zstd/Build/Table.lean) on success and
explains when the caller can use the result. The [linked FSE proof](sail/README.md#what-does-the-linked-fse-proof-cover)
checks both outcomes in Sail, including the table bytes in memory.

[CheckSailImage.lean](CheckSailImage.lean) compares all four public
Zstd calls in the linked RV64 image with the [reference ABI](RegScript/ZstdABI.lean).
Start with `zstdSizeABI` for prefix parsing and `zstdResidentABI`
for the [resident output](sail/README.md#what-does-the-resident-abi-proof-cover).
For larger outputs, `zstdPagedABI` checks the delivered pages and final
slot contents. `zstdPlanABI` checks the last use of each page during
decoding. The [paged proof guide](sail/README.md#what-do-the-paged-abi-proofs-cover)
explains the caller and host contracts, including why page callbacks
must be treated as provisional until the decoder succeeds.

For table safety on rejected streams, start with
[`Sequence.lookups`](RegScript/Zstd/Sequence/Blocks.lean)
and the [index bounds guide](PROOF_TRUST.md#can-a-sequence-index-an-uninitialized-table).
The [review guide](PROOF_TRUST.md#compact-zstd) maps the remaining
decoder functions to their models.

### Compile a Base program to a fixed circuit

Import [Symbolic.Spend](RegScript/Nano/Symbolic/Spend.lean) and open
`RegScript.NanoBase.Symbolic`. For a transaction, use
`Spend.compileRows tx idx paths program annex n ticks`. Supply the
decoded program, the optional annex including its tag, the stream
length and the tick balance before the entry charge. `paths` maps
each input index to its authenticated leaf and siblings, or `none`
when unavailable. The result is a fixed `Schedule n`. Evaluate it with
`schedule.eval w` for any `Vector UInt8 n`. Only the length of the
witness stream enters compilation.

* `Spend.rows_eq` proves that after authenticating the selected input,
  the result is `some (ReleaseHost.execute tx idx e paths ticks).isSome`
  for its envelope `e`. The circuit checks acceptance only. The caller
  authenticates the envelope, supplies the paths and sets the initial
  balance. The compiler derives the `0xda` TapLeaf hash and computes
  each SIGHASH from the transaction, spent outputs, site, flag and annex.
* [`activeCircuit`](RegScript/Nano/Symbolic/ActiveDispatch.lean)
  takes an explicit transaction context and VM context. It uses
  `Extensions.reader` for main and routines. Its symbolic handlers cover
  [direct CHAIN operands](RegScript/Nano/Symbolic/ActiveChain.lean),
  [framed vectors and SHA256STREAM](RegScript/Nano/Symbolic/ActiveStream.lean)
  and [authenticated path operations](RegScript/Nano/Symbolic/ActiveTap.lean).
  `activeCircuit_eq` compares the predicate with `Extensions.run`.
  The separate [`compileRows ctx program n budget`](RegScript/Nano/Symbolic/Dispatch.lean)
  uses the earlier grammar and compares with `ReleaseInterpreter.run`.
* [Word export](RegScript/Nano/Symbolic/Export.lean) checks the shared
  rows by reconstruction. A proved postorder emitter handles any failure
  of the optimization. `Schedule.size_le` bounds the number of rows by
  the unshared expression tree after expanding conditionals. The exporter
  stops counting once it knows the shared schedule fits this bound.
* To enforce a specific row budget, pass
  `Spend.circuit tx idx paths program annex n ticks` as `p` to
  `Schedule.within n p limit`. It stops before emitting an excess row
  and skips the fallback. `Schedule.within_eq` proves the cap and replay
  equivalence on success. An export error says nothing about acceptance.

### Sharing the continuation after a branch

The [control compiler](RegScript/Nano/Symbolic/Control.lean) compiles
both branch bodies before starting the next instruction. When each
arm has one live result with compatible storage, the compiler joins
those results and compiles the continuation once. A check inside an
arm contributes to the success condition only when that arm is taken.
An arm that always fails has no continuation.
[Predicate writes](RegScript/Nano/Symbolic/PredicateBit.lean) put the
computed bit in the low byte of an eight-byte word. They do not create
separate true and false execution paths before a branch.

[Virtual SELECT](RegScript/Nano/Symbolic/Select.lean) shares a condition
bit across changes to registers, bank cells and the unread stream.
Equal bytes retain their original wires. The compiler compares storage
layouts and visits the cells of modified banks, so compile time can
depend on bank size even when just a few wires change. If the arms
cost different amounts, the [tick balance](RegScript/Nano/Symbolic/Ticks.lean)
becomes a symbolic word. Each subsequent debit checks the balance
before subtraction. `Select.join_eq` proves that the joined state
represents the chosen arm, including rejection.

Joining requires equal register lengths, bank shapes, occupancy and
cell lengths, unread stream length, cursor positions and curve. When
these differ or an arm has several live results, execution can still
split into paths. No wire opcode or consensus behavior changes.

An eligible join is the default inside loops, calls and nested arms.
Only a short terminal suffix of main can justify duplicating the
continuation. The compiler considers up to eight equality checks or a
vector hash followed by up to seven checks. The estimate counts two
rows per equality argument byte and 1,024 rows for a hash with differing
direct register inputs that are already symbolic in both arms. It
preserves folded constant hashes. Selecting changed registers costs
three rows per differing byte plus the condition length and ten rows
for the test and mask. Ties favor joining.

The [regression programs](RegScript/Nano/Symbolic/Checks.lean) compare
exported rows against the same compiler with joins disabled. They
also count live continuations directly. Six independent register
choices, six guarded bank writes and a six-iteration conditional
loop each go from 64 live continuations to one.

| Program | Split | With joins |
|---|---:|---:|
| Six independent conditions, six live byte results | 5,013 | 210 |
| Six guarded bank writes with unequal arm costs | 8,591 | 1,156 |
| One changed byte before a 32-byte comparison | 181 | 102 |
| One changed byte before a one-byte comparison | 57 | 57 |
| Hash a witness word and the selected byte | 6,399 | 3,328 |
| Hash only the selected constant byte | 61 | 61 |

These measurements describe the fixtures. The estimate cannot guarantee
a smaller schedule for every program.

A row represents a word operation, whose hardware cost depends on its
width and operator. The cap applies to emitted rows only. Constructing
the symbolic expression can still take exponential space when branches
require both continuations. Schnorr expressions are built only on paths
reaching a signature check with valid lengths and enough budget.

Run `lake build RegScript.Nano.Symbolic.Checks` for the
[executable examples](RegScript/Nano/Symbolic/Checks.lean), including
assigned and reserved TXGET and SPECSTR selectors before a failing
VERIFY, direct CHAIN operands, framed SHA updates, missing paths,
transaction and annex changes, row limits, a witness-dependent branch
and a repeat through ordinal 255.

### Clock a NanoBase program

Choose this backend explicitly before symbolic expansion. The
[branch walkthrough](../posts/clocking-nanobase.md) compares the costs.
From the Lean directory run

```sh
lake build RegScript.Nano.CPU.Checks RegScript.Nano.CPU.Release
```

* [CPU.compile](RegScript/Nano/CPU/Clock.lean) takes a NanoBase
  `Body n` and returns a ROM with a public cycle count and fetch
  function. Use `rom.execute ⟨0, some frame⟩` to run it. Branches
  schedule both arms. Repeats share the body and multiply its cost.
* [CPU.netlist](RegScript/Nano/CPU/Transition.lean) exposes the
  bit-vector transition at `rom.width`. The caller supplies storage
  and public addressing. `CPU.unroll_eq` proves the composition of
  routed transitions for arbitrary input wires. Materializing that
  composition costs one transition per NanoBase clock.
* [CPU.processor](RegScript/Nano/CPU/Release.lean) takes transaction
  and presentation shapes. `CPU.receipt_eq` connects the historical
  closed bit program to `BaseMode.verify` for a stream, program item,
  control block and optional annex. It uses the historical 4HALF decoder.
  The count measures bit operations and control slots. It gives no
  practical size bound in RegScript ticks.

### Finding the Nano proofs

The modules live under `RegScript/Nano/`. Declarations keep the
`RegScript.NanoBase` namespace. Start with the [integrated verifier](RegScript/Nano/Verifier.lean)
for `--nano`. Follow [`ActiveScan.reader_eq`](RegScript/Nano/Program/ActiveScan.lean),
[`Control.activeRunWithEffects_eq`](RegScript/Nano/Control/Control.lean)
and [`Bank.activeEffects_eq`](RegScript/Nano/Bank/ActiveEffects.lean)
to compare the scanner, control flow and instruction effects with the
active interpreter. For the historical closed bit program, start with the
[receipt theorem](RegScript/Nano/Program/Receipt.lean) and trace one
instruction back to the input.

| Question | Where to look |
| --- | --- |
| Which inputs reach the program? | [Original spend](RegScript/Nano/Raw/Spend.lean), [directory spans](RegScript/Nano/Directory/Spans.lean) and [scanner membership](RegScript/Nano/Program/Membership.lean) |
| How do the instructions compose? | [Instruction induction](RegScript/Nano/Program/DataProgram.lean), [direct and batched calls](RegScript/Nano/Mounted/BatchAtom.lean) and [SIZE PROGRAM](RegScript/Nano/Values/SizeProgram.lean) |
| Which operations does a header select? | [Dispatch](RegScript/Nano/Presented/Walk.lean) combines instruction plans from `Walk/`. For example, follow a [bank instruction](RegScript/Nano/Walk/Bank.lean) into its [mounted read proof](RegScript/Nano/Mounted/BankRead.lean). |
| Which bits can change? | [Register, bank and cursor layout](RegScript/Nano/Storage/StoreFrame.lean), [writes](RegScript/Nano/Storage/WriteSequence.lean) and [site cache](RegScript/Nano/Site/Cache.lean) |
| How are the gates evaluated? | [Bit semantics](RegScript/Nano/Base.lean), [vector evaluator](RegScript/Nano/Circuit/Machine.lean) and [raw evaluation](RegScript/Nano/Raw/Evaluation.lean) |
| Where is the historical codec? | [4HALF frame](RegScript/Nano/FourH/Frame.lean). The [release compact decoder](RegScript/ZstdABI.lean) has separate proofs. |

From `lean/`, run the instruction examples and the three standalone
comparisons with the Base semantics.

```sh
lake build RegScript.Nano.Walk.{Bank,Batch,Fields,Hash,Payload,Sha}Checks
lake env lean --run CheckNanoDirectory.lean
lake env lean --run CheckNanoSites.lean
lake env lean --run CheckNanoTransaction.lean
```

The [stack examples](RegScript/Nano/Walk/BankChecks.lean) exercise
the standalone operations. The release assigns `0x16` and `0x17` to
program slices. Policy bytes `0x18` through `0x1a` are success markers. [`noStackAtom`](RegScript/Nano/Stack/StackWidth.lean)
proves the scanner cannot emit an ordinary operation for any of them.

### Finding the RV64 proofs

Start with the [release inventory](RegScript/RVProofs.lean) for the
theorems required by the build. Under `RegScript/RV/` each directory
groups the proofs for a linked image or operation. The shared instruction model
and the [linked execution rules](RegScript/RVLinked.lean) live in
`RegScript/`.

| Directory | Entry point for review |
| --- | --- |
| `Verifier/` | [Linked image](RegScript/RV/Verifier/Code.lean), [entry gates](RegScript/RV/Verifier/Entry.lean), [packed ID decision](RegScript/RV/Verifier/BatchId.lean) and [Sail execution](sail/README.md) |
| `Reserve/` | [Check transaction reservation arguments](RegScript/RV/Reserve/Entry.lean), [select one item](RegScript/RV/Reserve/Item.lean), [advance](RegScript/RV/Reserve/Add.lean) and [return](RegScript/RV/Reserve/Return.lean) |
| `Tree/` | [Read the Huffman weight header](RegScript/RV/Tree/Header.lean) and [unpack one direct weight](RegScript/RV/Tree/Nibble.lean) |
| `Load/` | [Check all header widths](RegScript/RV/Load/Width.lean), [load flat sections](RegScript/RV/Load/Parsed.lean), [dispatch Huffman sections](RegScript/RV/Load/CodedInput.lean), [reject missing trees](RegScript/RV/Load/Tree.lean), [load four reused streams](RegScript/RV/Load/FourReuse.lean) and [follow raw, repeated and reused literals through paged emission](RegScript/RV/Load/Emit.lean) |
| `Copy/` | [Copy a literal request to contiguous memory](RegScript/RV/Copy/Wire.lean) |
| `Emit/` | [Emit into contiguous output](RegScript/RV/Emit/Wire.lean), [emit into pages](RegScript/RV/Emit/PagedWire.lean), or [follow a literal run with a match](RegScript/RV/Emit/Pair.lean) |
| `Match/` | [Copy a match across pages and resume after callbacks](RegScript/RV/Match/Native.lean) |

### Checking the release proofs

From `lean/`, build the [release target](RegScript/Release.lean),
check that the generated C is current and replay the proofs in Lean's
kernel.

```sh
lake build RegScript.Release RegScript.Nano.Symbolic.Checks RegScript.Nano.Raw.ActiveChecks generate_c
lake exe generate_c --check
lake env lean -DwarningAsError=true CheckActive.lean
lake env leanchecker --fresh RegScript.Release
```

The [mutation tests](check_source_changes.py) also change the generator
and its tree projection together. Run `python3 -B check_source_changes.py`
after the build to check the independent behavior proofs.

`lake build` and [the package import](RegScript.lean) select
`RegScript.Release`. Earlier source comparisons and the old
`RegScript.Tests` suite depend on retired instructions. Run them in
the [matching historical checkout](#reproduce-the-previous-complete-c-source-theorem).
The historical CI job uses that checkout's Lake targets and verifier.

The two-instruction example reads seven bytes and checks that they spell
`bitcoin`. It accepts with 995 of its 1,000 ticks left. Change one byte
to see the executable specification reject it.
[Run RegScript Base](#run-regscript-base)

| Component | Checked property |
| --- | --- |
| Current RV64 verifier | [Sail checks 12,072 verifier and decoder words](sail/README.md#extended-verifier) and [41 memory instructions](sail/README.md#how-does-a-memory-call-run). The [standalone and pooled proofs](PROOF_TRUST.md#public-verifier-execution) cover resident execution through return under the memory and service contracts. Unicorn exercises both entries on the [same executable](RegScript/RV/Verifier/current.sha256). |
| Linked compact Zstd | [All four public calls](PROOF_TRUST.md#compact-zstd-in-the-release-image) agree with the reference ABI under the stated host and memory contracts. The proofs cover rejection and, on success, the size, output bytes, enabled page deliveries and decoder last-use entries. |
| Linked RV64 helpers | [33 entries, including eight linked callers](PROOF_TRUST.md#linked-rv64-helpers) have machine-byte proofs covering readers, pricing, budget and cache updates, and Zstd operations. The [paged match proof](PROOF_TRUST.md#how-far-does-the-match-proof-run) covers the wire result, slot contents, last-use updates and every page delivered through return, including early rejection. The [literal copy proof](PROOF_TRUST.md#which-literal-copies-are-verified) covers raw and repeated copies and arbitrary splits of a Huffman request on a contiguous destination. The [literal emitter](PROOF_TRUST.md#how-far-does-literal-emission-run) covers contiguous and paged output through return, including the cursor and pages delivered before a failed fragment. The [paired proof](PROOF_TRUST.md#can-a-match-consume-the-output-of-the-literal-emitter) passes the emitter’s RAM to the match and preserves unread literals in decoding mode. These separate helper images model `memcpy`, `memset` and the visitor as external calls. [Sail checks](sail/README.md) also cover the eight leaves without data accesses. |
| Word encoding | All 64 bits survive little-endian register serialization, `LOAD32` zero-extends four little-endian bytes, and canonical CompactSize round-trips every unsigned word. [Encoding](RegScript/WordEncoding.lean) |
| Program header and effective weight | For every byte string, the C parser model and the specification agree on acceptance, memory region count, contribution, and bytes left unread. An accepted ULEB32 value has one encoding. A series of debits succeeds exactly when the budget covers it. Each input must cover its own debits. Block execution uses at most four ticks per unit of effective weight. [Header proof](RegScript/Header.lean) · [Compute rules](RegScript/Compute.lean) |
| Internal budget reader in C | The standalone C verifier calls this kernel on one input. The kernel may stop adding contributions as soon as the total exceeds the limit. It returns the same result as adding the entire transaction first. On valid witness sizes, the running sum fits in 32 bits. [Imported function](RegScript/CSource/Reserve/Entry.lean) · [Arithmetic](RegScript/Admission.lean) |
| Scheduled transactions | Admission uses authenticated declarations and physical witness sizes. Each successful input accounts for its own allowance, including unused ticks. [Ordered inputs](RegScript/ReleasePool.lean) · [Path table and accounting](RegScript/ScheduledActivePool.lean) |
| C source model for Base | With workspace available, the resident and scheduled source models agree with the corresponding verifiers on verdict, balance and five counters. On success, ticks used plus ticks left equal the starting balance. Failure clears the balance and work counters. [Source comparison](RegScript/CSource/Public/Active.lean) · [Resident accounting](RegScript/ActiveBase.lean) · [Scheduled accounting](RegScript/ScheduledActive.lean) |
| SHA-256 work charges | The C charge calculations agree with the specification on permitted sizes. The chain charge counts the SHA-256 blocks in each full preimage. Pricing the initial Merkle leaf at the parent rate rounds up by at most one tick. [C pricing](RegScript/CSourceCompute.lean) · [Zero-round example and proof](PROOF_TRUST.md#where-can-c-hash-pricing-disagree-with-natural-numbers) · [Charge bounds](RegScript/Compute.lean) |
| Memory regions and routines | The directory limits the shared arena to 520,000 bytes. The directory fixes the cursor bindings and the stored body addresses for nested calls. [Physical state](RegScript/CSource/Physical/ActiveEngine.lean) · [Routine execution](RegScript/CSource/Physical/ActiveWalk.lean) · [Directory spans](RegScript/Nano/Directory/Spans.lean) |
| Compact Zstd | For every tagged item and physical size, the C decoder model and executable Lean decoder agree with the wire model on rejection, output bytes and the sequence trace. [Decoding](RegScript/ZstdNativeDecode.lean) · [Four C entry points](RegScript/ZstdABI.lean) · [Proof scope](../studies/stark/zstd16/README.md#what-lean-proves) |

The memory region proof checks that `EMPTY` starts with zero live cells and
`FILL` initializes every cell.
It also checks that a write by age changes the right entry and keeps the
count, order, and other entries intact. The proof applies to both
fixed-width and variable-width values.

### What the verifier theorem compares

[`Headline.base_active`](RegScript/ActiveBase.lean) starts from a
transaction, selected input, physical witness, path service and tick
balance. It authenticates the original witness and checks admission
using the transmitted program size. [`ReleaseHost.execute`](RegScript/ReleaseSpend.lean)
charges entry on the decoded program and runs the active instructions.
Failure gives a false verdict, zero balance and zero counters.
Success fixes both remaining balances, the amount spent, dispatches,
hash calls and compression blocks. The theorem compares natural numbers
so a wrapped 32-bit counter cannot satisfy it.

[`Public.active_resident`](RegScript/CSource/Public/Active.lean) connects
the resident source model to this result. It uses the
[native Zstd model](RegScript/ZstdABI.lean) for decoding and
[`PhysicalBody.runNative_eq`](RegScript/CSource/Physical/ActiveNative.lean)
for execution. The latter covers programs up to 4,000,000 bytes with
workspace available. The [physical reader](RegScript/CSource/Physical/ActiveReader.lean)
scans main and routine spans. The [native walk](RegScript/CSource/Physical/ActiveWalk.lean)
rereads the visited byte ranges, including repeat bodies and aliased
routine calls, with the [physical instruction effects](RegScript/CSource/Physical/ActiveEngine.lean).
The proof distinguishes a missing transition from a defined rejection.
[`activeReport_eq`](RegScript/CSource/Physical/ActiveNative.lean) proves
the outer driver finishes even when validation fails.

[`ReleaseTransport.raw_first`](RegScript/ReleaseTransport.lean) gives a
matching raw commitment priority even when the first byte is `04`.
The [resident authentication proof](RegScript/ReleaseHost.lean)
requires the output commitment to match for every successful resolution.

For larger compact items, [`Scheduled.active`](RegScript/ScheduledActive.lean)
checks execution reads as it runs the active instructions. The CLI retains
the decoded program and builds an expiry array once per scheduled input.
An instruction can reach an earlier page only if its slot still holds
that page. [`activeRun_success`](RegScript/ExecutionActive.lean) proves
that an accepted run produces the same full state as execution without
page constraints. `activeUnrestricted` also covers failures when the
reader permits every access. [`Public.active_scheduled`](RegScript/CSource/Public/Active.lean)
compares the source model with `Scheduled.active`, including rejection
on a missing page. [`Scheduled.active_resident`](RegScript/ScheduledActive.lean)
proves that resident Base returns the same observation on unscheduled
inputs and rejects presentations that need a tape.

[`Scheduled.activeTransaction_iff`](RegScript/ScheduledActivePool.lean)
characterizes the ordered receipts after admission. The transaction
verifier builds a shared table of authenticated paths by original input
index. `presentedPaths_register` identifies the selected path for each
participating input and `presentedPaths_other` excludes unrelated inputs.
`active_conservation` proves that each receipt’s spent and remaining
ticks sum to four times that input’s allowance.

[`Public.active_transaction`](RegScript/CSource/Public/ActivePool.lean)
proves the same whole-transaction result with the native decoder model
and source reservation logic, assuming workspace availability. It
uses the same witnesses for admission, the path table and execution.

[`ActiveTrace.physical`](RegScript/ExecutionTrace.lean) relates the
active field reads to a forward buffer with arbitrary initial contents.
The trace includes reads in executed branches, loops and routines.
[`admitted_cost`](RegScript/CSource/Reserve/Transaction.lean) checks
that re-reading the selected input through the imported C reservation
loop gives exactly its meter and weight surcharge.
The host supplies the ordered spent
outputs and witnesses, identifies participating inputs, verifies other
spends and enforces block weight. [Mixed spend tests](RegScript/ScheduledExamples.lean)

The [GoodDecode proof](RegScript/GoodDecode.lean) for the historical
LRU alternative takes a chronological list of frame IDs. For any positive reload tariff,
`goodDecode_iff` proves exactly when all repeat accesses hit.
`cache_prefix` proves the inclusion property for a larger LRU and
`of_small_program` covers byte offsets below 128 KiB.

The [forward schedule proof](RegScript/PageSchedule.lean) starts with
the final decoder position requiring each page. `feasible_iff` proves
that a valid sequence of replacements exists exactly when the live
pages fit at each arrival. `greedy_of_fits` constructs one by choosing
the lowest available slot. `six_bit_tape` specializes this to 64 slots
and one six-bit choice per subsequent page. [Packing](RegScript/ZstdPack.lean)
proves exact recovery of these choices and zero high padding.
[`ActiveTrace.feasible_iff`](RegScript/ExecutionSchedule.lean) applies the
criterion to the actual matches and execution reads. It holds for
fixed P2 blocks which already decode with some schedule. The new
schedule must satisfy both sets of reads.
[`transaction_repack`](RegScript/ScheduledTransactionRepack.lean)
constructs a greedy replacement of the same length for an accepted
scheduled input. If the changed item misses the raw commitment, the
entire table of authenticated paths stays the same. Every input sees
the same sibling data, every receipt is preserved and the block weight
balance is unchanged. To check from `lean/`, run

```sh
lake build RegScript.GoodDecode RegScript.PageSchedule RegScript.ExecutionSchedule
lake env leanchecker --fresh RegScript.GoodDecode
lake env leanchecker --fresh RegScript.ExecutionSchedule
```

The [compact Zstd study](../studies/stark/zstd16/README.md#what-lean-proves)
walks through the proof of [`Native.decode_eq`](RegScript/ZstdNativeDecode.lean).
It holds even on malformed inputs. [`decode_bounds`](RegScript/ZstdDecode.lean)
bounds the work of the trace parsed from an accepted item. For P2,
the proofs cover [slot contents and completed pages](RegScript/ZstdPhysical.lean)
and the [last match read of each page](RegScript/ZstdPlan.lean).

Lean generates the 31 functions and seven constant arrays in `z16.c`.
The kernel checks the function trees imported from Clang. There are
also checks on eight record definitions and the table initializers.
The [review guide](PROOF_TRUST.md#compact-zstd) identifies where the
meaning of an operation still needs human review. [Differential tests](check_zstd.py) compare the compiled C
decoder with Lean on the size query, rejection, every output byte and
the P2 lifetime table. The last command requires Python 3.14 with
`compression.zstd` and a C11 compiler.

```sh
lake build RegScript.ZstdABI RegScript.ZstdFseState
lake env leanchecker --fresh RegScript.ZstdABI
lake env leanchecker --fresh RegScript.ZstdFseState
python3 -B check_zstd.py
```

The default CLI uses [scheduled verification](RegScript/ScheduledActive.lean)
above 128 KiB for compressed programs. Raw programs of any admitted size
have no schedule. Base and integrated Nano require resident inputs.
The [funded tests](check_scheduled.py) change only the first choice
on two presentations that decode to the same program. Evicting page 0
rejects a call to that page. Skipping the call still passes.
[Physical machine](RegScript/CSource/Physical/README.md) ·
[Independent execution](RegScript/ReleaseInterpreter.lean) · [Authenticated transport](RegScript/ReleaseTransport.lean)

### One tape for all spends

[`GoodSchedule`](RegScript/GoodSchedule.lean) asks whether one replacement
tape can preserve the `Extensions.run` result for **every** transaction
context, path provider, host, argument stream and starting balance.
The question fixes the compressed
blocks and assumes they already decode successfully. Through 128 KiB
there is no tape. For a larger program, `feasible_iff` requires in-bounds
reads on successful executions and enough slots at every page arrival.

1. When page `i` arrives, keep every earlier page needed at frontier
   `i` or later by a match or by **any** successful execution. This
   union is exact because every execution uses the same replacements.
   A rejected resident run can only reject under scheduling.
2. The incoming page needs one slot. If 64 older pages are live, each
   needs a distinct slot. Otherwise, reuse a free slot. The
   [slot solver](RegScript/SlotSchedule.lean) proves both outcomes by
   tracking one inclusive expiry per slot. At the 4,000,000-byte limit
   there are 1,954 pages, at most 1,890 replacements and at most
   120,960 slot probes once page lifetimes are available.
3. Pick one successful execution for each conflicting page that
   requires an execution witness. Decoder demand already covers the
   others. [`finite_obstruction`](RegScript/GoodSchedule.lean) proves
   that at most 64 successful traces suffice to rule out every tape.
   An out-of-bounds trace alone suffices when the byte bounds fail.

Discovering all possible reads is a separate problem. A branch may
revisit old pages only if a witness satisfies an arbitrary predicate.
[`assess_spec`](RegScript/UniversalSchedule.lean) certifies answers
given sound lower and upper bounds. The result is uncertain precisely
when the lower bound fits and the upper bound overflows. The
[authoring tool](../demo/program_schedule.py) can also stop at a work
limit. Its static scan and its translation into bounds are tested in
Python, outside the Lean proof.

[`shorter_iff`](RegScript/GoodSchedule.lean) separates strict savings
from tape feasibility. Retaping keeps the whole tagged item length
fixed. Changing the match parse can change both size and lifetimes.
A shared tape alone gives no guarantee about witness weight, expansion
limits, authentication or transaction funding.

### When a shared tape is guaranteed

For each successful resident run, take an in-bounds trace of byte reads.
Choose one set of pinned pages across all runs. For each read outside
that set, bound how many pages it lies behind the furthest read so far
by `back`. Include instruction fetches, return sites and `PROGRAM` reads.
The [read proof](RegScript/ReadWindow.lean) shows that this condition
is equivalent to each unpinned page `p` expiring by `p + back`.

The [match proof](RegScript/ZstdMatchWindow.lean) starts from successful
wire decoding above 128 KiB. A copied byte at distance at most 16,384
uses a source at most eight 2,048-byte pages earlier. This holds for
every byte of a match, including overlaps and page crossings. Take
`history = 8`, or a smaller bound established for those blocks.

At arrival `i`, any earlier page outside the pinned set that is still
needed must be among the preceding `max(back, history)` pages. Both
windows end at the same frontier. Count their union once and leave
one slot free for `i`. [`automatic`](RegScript/ScheduleBounds.lean)
therefore gives a single packed tape preserving decoding and every
interpreter result whenever

```
number of pinned pages + max(back, history) + 1 ≤ 64
```

| Match restriction | Execution lookback outside pinned pages | Guaranteed pinned pages |
|---|---:|---:|
| Any P2 stream | ≤ 8 | 55 |
| All resolved distances ≤ 6,144 bytes | ≤ 3 | 60 |
| Every copied byte stays in its page | ≤ 1 | 62 |
| Every copied byte stays in its page | 0 | 63 |

For routines in a pinned prefix, `forward_main` allows arbitrary calls
between increasing main reads. `main_chunks` also allows stretches of
arbitrarily ordered reads inside a 255-byte span, including visits to
a repeated body. Such a span can cross one page boundary. These lemmas
take trace hypotheses. The Python
[authoring tool](../demo/README.md#laying-out-a-large-program) derives
bounds separately and is outside the proof.

Exceeding a sufficient bound leaves the exact test open. Pins can
overlap match sources or expire early. Conversely, `obstruction` rules
out every tape given 64 distinct earlier pages, each justified by a
match lifetime or a successful trace reading that page after reaching
the arrival. Even a one-byte read can force a whole page to survive.

#### Reusing slots over time

With unrestricted P2 history, [`shared_of_lifetimes`](RegScript/ScheduleLayouts.lean)
allows the 55 older pages to change at every arrival. Let `last[p]`
bound the furthest page reached before any read of page `p` across
all successful executions. At arrival `i`, count pages with
`p + 8 < i ≤ last[p]`. The preceding eight pages already have space.
Several useful layouts keep that count at or below 55.

* **Early retirement** (`routine_tail`). If main starts on page `m`
  and never looks back more than eight pages except into earlier
  routines, pages `m-55` through `m-1` may stay live indefinitely.
  Finish reading any earlier page `p` by frontier `p+63`. With 60
  contiguous routine pages immediately before main, all 60 can be
  used through page `m+3`. Retire the oldest before `m+4`, then one
  more before each of the next four arrivals.
* **Spaced reads** (`stride`). If only multiples of `s > 0` are ever
  read more than eight pages back, they may be read up to `8 + 55s`
  pages back. At `s = 8` that is 448 pages or 896 KiB.
* **Sparse execution** (`automatic_sparse`). All paths together can
  touch any 56 fixed pages, including instruction reads, in any order.
  The highest page never needs to survive a later execution frontier.

The count can increase only at `p+9` for a page `p` that might live
that long. Given `K` distinct candidate pages, `deadlines` lets a
checker skip the first 55 in ascending order. For 60 candidates this
leaves at most five arrivals to check once the lifetimes are known.
These are sufficient conditions. Programs outside them can still
pass the exact capacity test.

#### Checking a sparse program directly

[`ScheduleFootprint.Layout.check program pages`](RegScript/ScheduleFootprint.lean)
takes decoded bytes and a proposed list of up to 56 page numbers,
counted from zero at the start of the program directory. It uses the
active parser to check both arms of each `IF` and all possible
`SLICE … PROGRAM` reads. Inside a `REPEAT`, it checks indexed reads
for every ordinal of the innermost loop. It visits each loop body once
without expanding nested loops. Uncalled routines can supply data.

If the check returns true, `trace` supplies a bounded trace for
every transaction context, host, input and budget. Given a successful P2 decode above
128 KiB, `shared` then proves that one replacement tape preserves
that decode and every interpreter result. The check says nothing
about spend validity. It returns false for main code containing
routine calls or success markers and for layouts outside its bound.
A false result leaves schedulability open.

### What the proof assumes

The generator and the Clang tree checks are independent.
The [reverse check](PROOF_TRUST.md#which-functions-come-back-as-lean-programs)
reconstructs the imported functions as typed Lean programs. The kernel
[repeats the import](RegScript/CSource/Clang/Release.lean) on each
record, including the portable alternative for `floor_log2`.
The 85 shared-language bodies match the normalized Lean records
field by field. For the 32 specialized helpers the reconstructed trees
match the inputs to the individual proofs.
The [decoder proof](RegScript/Zstd/Recovery.lean) compares all 31
projections under a single `size_t` layout and checks both implementations
of `floor_log2`. The [review guide](PROOF_TRUST.md) distinguishes
proofs that evaluate the generated operations directly from proofs
that model the behavior of a fixed sequence of C statements.

The release tree checks target LP64. Some individual proofs also
cover 32-bit `size_t`. The active source comparisons assume available
workspace. For the earlier instruction model,
the [fresh workspace proofs](RegScript/CSource/Public/Resident.lean)
distinguish three outcomes. A failed constructor prevents the call.
A failed bank allocation clears the outputs and sets the workspace
error. Otherwise the verdict and counters agree with the ordinary
interpreter, including on rejection. The [review guide](PROOF_TRUST.md#what-does-a-fresh-workspace-guarantee)
describes when a workspace can retain an earlier error.

The caller supplies the object layout, separate valid buffers and
allocator replies. The comparisons that report only a receipt assume
enough memory. The host supplies the specified transaction, hash,
signature and curve services, including any `CHAIN` accelerator.

Applying the result to a binary also relies on the compiler, C library,
and selected crypto provider. External cell storage has its own proof
boundary. The block-level bound assumes the transaction contributions
have passed the admission checks. [Workspace](RegScript/CSourceDeclaredWorkspace.lean) ·
[Entry](RegScript/PooledEntry.lean) · [Transaction reservation](RegScript/Admission.lean)

The historical C++ 4HALF decoder model and its independent wire decoder agree on
every input and physical witness size. They either both reject or
produce the same bytes. The native interface proof includes the buffer
capacity supplied by the caller, arbitrary initial output bytes, and
null buffer pointers. A separate proof bounds table indexes when an
input ends mid-symbol.
[Native decoder](RegScript/FourHNativeDecode.lean) · [Symbol bounds](RegScript/FourHNativeSymbolBounds.lean) · [Historical wire model](RegScript/FourHWire.lean)

### Run RegScript Base

From `lean/`, build the native executable with `lake build regscript_base`.
The executable uses the Lean decoder and needs no system Zstd installation.
Run `.lake/build/bin/regscript_base` for
[`Scheduled.active`](RegScript/ScheduledActive.lean), or add
`--base` for resident [`BaseMode.active`](RegScript/ActiveBase.lean).
Both use the active `0xda` instructions. The default accepts scheduled
presentations and checks each execution read against the supplied tape.
Send one JSON object per line on stdin. Each reply is one verification
receipt. The following request runs a two-instruction example that
reads and checks seven bytes. Paste it as one line.

```json
{"version":2,"lockTime":0,"inputs":[{"txid":"0000000000000000000000000000000000000000000000000000000000000000","index":0,"spent":{"amount":1000,"script":"5220177231c0db5afdf064ab801aa633f418216dd3cbc27d45021d5505b3f4a8371b"},"sequence":4294967295}],"outputs":[{"amount":900,"script":"51"}],"inputIndex":0,"ticks":1000,"witness":["626974636f696e","000007c087626974636f696e","db"]}
```

The expected reply has `ok` true, `successMarker` false, 5 ticks spent,
995 remaining, two dispatches and zero hashes. Change the first witness
byte to see a rejection with a zero balance and zero receipt. Supply
every input, spent output and new output for signature hashing and
`TXGET`. [`SPENDING_TOTAL` and `TX_FEE`](RegScript/Extensions/TxGet.lean)
include all inputs and outputs, even when only one input executes.
In single-input mode only the selected input has a witness, so
[`Scheduled.singlePaths`](RegScript/ScheduledActive.lean) exposes only
its authenticated path to `INPUT_LEAFHASH` and `LOADPATH`.
Transaction IDs use serialized outpoint byte order. Amounts are integer
satoshis, scripts and witness items are hex strings, and `ticks` is the
allowance in ticks for this input. JSON parsing errors terminate the
process with an input error.
[CLI](BaseRunner.lean) · [Resident modes](RegScript/Resident.lean) · [Signed replay](#replay-current-spend-fixtures)

**How did this input succeed?** Single-input replies set
`successMarker` when the selected verifier accepted through structural
SUCCESS. The runner checks that verifier’s reader on the authenticated,
decoded program. A completed empty main also dispatches zero instructions
and leaves this field false. Rejections always leave it false.
[`ReleaseHost.marker_run`](RegScript/ActiveScan.lean) proves that a funded
marker stops after directory initialization with the stream untouched.

For a policy check on decoded bytecode, pass `--scan` and send one
request per line.

| Request | Reply | [`rs_scan_program`](../interpreter/register_script.h) |
| --- | --- | --- |
| `{"program":"00"}` | `"complete"` | `RS_SCAN_COMPLETE` |
| `{"program":"00f0"}` | `"success-marker"` | `RS_SCAN_SUCCESS` |
| `{"program":"00b030"}` | `"success-marker"` | `RS_SCAN_SUCCESS` |
| `{"program":"00d0"}` | `"invalid"` | `RS_SCAN_INVALID` |
| `{"program":"00d04c"}` | `"invalid"` | `RS_SCAN_INVALID` |
| `{"program":"00d04d"}` | `"complete"` | `RS_SCAN_COMPLETE` |
| `{"program":"00d04e"}` | `"complete"` | `RS_SCAN_COMPLETE` |
| `{"program":"00d04f5220"}` | `"success-marker"` | `RS_SCAN_SUCCESS` |

The retired `b0 30` encoding signals SUCCESS. In the active
[packed reader](RegScript/Extensions/Packing.lean), `d0` needs a
selector. TXGET selector `4c` needs an index for `OUTPUT_SCRIPT`.
Selectors `4d` and `4e` select `SPENDING_TOTAL` and `TX_FEE` without
an index. Reserved selector `4f` stops the scan before the trailing
`VERIFY`. [Executable scan cases](check_spends.py)

The [public scanner](RegScript/ActiveScan.lean) covers unused routines
and both IF arms. Preflight alone says nothing about authentication,
funding or runtime success. [`activePreflight_eq`](RegScript/CSource/Physical/ActiveScan.lean)
compares all three outcomes with the physical reader.

Pass `--transaction` to [reserve and settle](RegScript/ScheduledActivePool.lean)
a whole transaction. Replace `inputIndex`, `ticks` and the top-level
`witness` with `blockRemaining` in WU after charging the header, counts,
other inputs, outputs and all other weight outside the RegScript inputs. Give each input its own
`witness` array and an explicit `regscript` boolean. For unrelated
inputs, `[]` means a serialized empty stack and `null` means no
witness field. The host supplies this classification and verifies all
unrelated inputs. A transaction with any participating input must
serialize every sibling stack. The runner indexes the authenticated
paths of participating inputs by their original transaction positions.
Unrelated inputs retain their ordinary transaction fields and have no
selected path. Use this mode for a program that reads a sibling’s
`INPUT_LEAFHASH` or uses `LOADPATH` on another input.

For the example above, set `blockRemaining` to 1000 and move the same
witness into the input with `regscript` set to true. The reservation
costs 188 WU, leaving 812 WU. The input starts with 752 ticks.
The single receipt spends 5, leaving `remaining` equal to 747.
The runner lists the five counters for each participating input in
order under `receipts`. Use `--scan` on the decoded programs for
per-input marker diagnostics in this mode.
A failed transaction returns
`{"ok":false}` without publishing partial receipts.
[Signed example with three inputs](check_scheduled.py)

Pass `--nano` for integrated Nano on the same single-input JSON.
[`NanoBase.active_eq`](RegScript/Nano/Verifier.lean) proves agreement
with resident Base for any shared decoder, transaction, witness, input
index, path service and starting balance. [`Headline.source_nano_eq`](RegScript/Headline.lean)
adds the source model under its workspace assumption. The two
[partial substitutions](RegScript/ActiveBase.lean) also run the active
instructions. `--nano-hash` uses Nano SHA-256. `--nano-frame` also
uses the compiled Nano reader and commitment comparison.

Pass `--nano-packed` to run the active witness circuit with packed values
between instructions. It shares the admission checks, scanner and
control compiler with `--nano-raw`, which expands the stream circuit into
individual gates. Both accept raw and resident compact Zstd presentations.
They take the authenticated paths supplied to Base.

The [public projection](RegScript/Nano/Raw/ActivePlan.lean) reads the
transaction, input index, path service, item, control, optional annex
and balance from bit frames. Those values and the stream length
specialize one program shared by **all** stream contents of that length.
The program can change when the public values change.
[`staged_program_eq`](RegScript/Nano/Raw/ActivePlan.lean) proves the result
for any initial scratch and output pins. [`program_eq` and `verify_eq`](RegScript/Nano/Raw/Active.lean)
connect the 161 output bits to Base, including rejection, malformed
witness lists, early markers and all five counters.
[`Packed.verify_eq`](RegScript/Nano/Raw/Packed.lean) proves packed execution
returns exactly the same observation as the expanded circuit.

The historical [`RawSpend.program`](RegScript/Nano/Raw/Verifier.lean)
fixes only the input shapes and includes the earlier 4HALF decoder
and instruction grammar. Its [receipt proof](RegScript/Nano/Program/Receipt.lean)
targets `BaseMode.verify`. The active CLI uses `BaseMode.active` as its
reference.

From `lean/`, run `python3 -B bench_modes.py --single-pass` to check
one authenticated spend per mode on each workload. Omit `--single-pass`
for calibrated timings. The [benchmark](bench_modes.py) compares
integrated Nano, resident Base and native C on the same inputs. It
checks the preflight result before timing and the receipt on every
iteration. The Lean driver prepares the authenticated path service
before starting the timer. The suite includes both SHRINCS paths, the
157-byte FIPS program with direct CHAIN operands, its fixed-slot
counterpart and a TXGET, LOADPATH and TAPBRANCH example.

Use `--nano-hash` or `--nano-frame` to time the partial substitutions.
Use `--nano-packed` to time the active witness evaluator on signed
programs. To expand a small circuit, run
`python3 -B bench_modes.py --nano-raw --spend empty-main --single-pass`.
Expanding a large signature circuit can exhaust time or memory.

The [spend replay](check_spends.py) checks packed execution on every
signed raw and compact fixture. It also checks expanded circuits on
small programs. The [circuit tests](RegScript/Nano/Raw/ActiveChecks.lean)
exercise direct CHAIN, TXGET, TRIM, LOADPATH, TAPBRANCH, framed
hashing and rejection using literal expected receipts.
Adding `--nano-raw` to the replay requests expansion on every signed
presentation as well.
For more scalar tests, run `python3 -B check_raw_boundaries.py --nano-raw`
after building the benchmark executables. The checks cover CompactSize,
a skipped repeat before a positioned SIGHASH, literal and register
Schnorr expectations on an explicit curve and calls over shared memory.
The positioned case checks the digest against a witness and rejects
the unpositioned digest.
[Measurements and methodology](../posts/running-regscript-base.md#how-fast-are-the-executable-paths)

### Replay current spend fixtures

From `lean/`, run both parts of the
[`active-model-agreement` CI job](../.github/workflows/pages.yml).
The [receipt check](check_spends.py) uses Python 3.14 with
`compression.zstd` and Node.js. The [native replay](check_native_spends.py)
builds the C library with Make and needs `libcrypto` and `libsecp256k1`
available through `pkg-config`.

```sh
lake build RegScript.Release RegScript.Nano.Symbolic.Checks RegScript.Nano.Raw.ActiveChecks
lake env lean -DwarningAsError=true CheckActive.lean
```

```sh
CC=clang python3 -B -u check_spends.py
```

**Check what the theorems prove.** CI builds `RegScript.Release`
first and reuses it for the symbolic checks. [CheckActive](CheckActive.lean)
requires `Headline.base_active` and `Spend.rows_eq` to prove the stated
receipt and circuit properties against `ReleaseHost.execute`. It also
checks the resident, scheduled and whole-transaction source comparisons
and agreement with integrated Nano, both partial substitutions and
the packed and expanded scalar evaluators. It permits only
`propext`, `Classical.choice` and `Quot.sound` in those proofs. The
[release kernel replay](#checking-the-release-proofs) is a separate job.

**Compare every signed receipt.** The replay uses one corpus for the
resident, scheduled, integrated and packed executions, including every
smaller compact Zstd presentation with its own physical reservation. Native C, Python and
[public Lean](ReplaySpends.lean) require an ordinary scan for signed
fixtures. Each of these modes must match the verdict, marker
flag, balance and all five counters. The job checks full funding, exact
funding, one tick short and a changed program for every presentation.
It also checks a changed key-hash signature. The replay step still runs
when the theorem check fails so both kinds of failure remain visible.

**Why these checks matter.** Earlier proofs compared implementations
that shared the old grammar. The test harness excluded five SLH-DSA
programs and both SHRINCS paths from the Base and Nano comparison
because those models lacked direct `CHAIN` operands. It added
`feature-tour` only after the comparison. The old scanner treated
an assigned operation in that program as structural SUCCESS
and accepted after 127 ticks with zero dispatches. The active models
execute 265 instructions, spend 1,407 ticks and reject at 1,406 ticks
on both raw and compact presentations.

The current corpus includes 58 raw and 15 compact spends for native C
and public Lean. Scheduled, Base, Nano hash, Nano frame, integrated Nano
and packed Nano each run 293 checks on these presentations. The
[signed fee limit](../web/wasm/introspection_samples.py) exercises
both unindexed amount fields in raw and compact form. It requires
`100 × TX_FEE ≤ SPENDING_TOTAL` and a signature over the transaction.
Both forms execute 13 instructions for 254 ticks.

For the other checks, run the following commands separately.

```sh
lake build RegScript.SLHSpec RegScript.Schnorr regscript_base
python3 -B check_scheduled.py
python3 -B check_slh.py
python3 -B check_four_h.py
```

[`check_scheduled.py`](check_scheduled.py) checks 68 scheduled inputs,
13 transactions and nine `TXGET` cases in each of four resident modes.
A mixed transaction includes an input validated outside RegScript
in both totals. Changing an output by one satoshi breaks its fee check.

The historical 4HALF differential includes the committed Finney transaction, all
single-bit mutations and truncations of Moik’s published example, and
separate malformed Huffman headers. With a generated Stwo fixture, run
`python3 -B check_four_h.py --stwo ../build/unified-deque/final-proof`
to check its 5,867-byte tagged item against the original program.
[Wire differential](check_four_h.py)

[Public Lean replay](ReplaySpends.lean) checks the program commitment,
BIP 341 digest, authenticated path, serialized witness budget and work
counters. For the direct `CHAIN` examples, it also rejects a changed
signature randomizer and a transaction with a changed locktime. For
standard SLH-DSA it extracts the embedded public key and checks the
signature independently with `SLH128s.verify`. The signed key-hash
controls include a depth-zero spend and an independent BIP 340 check.
[Authenticated execution](RegScript/ReleaseSpend.lean)

## Reproduce the previous complete C-source theorem

The proof and spending-policy walkthroughs below describe revision
`e93dc658`, which precedes the fixed-word and routine ISA changes.
The historical proof job checks out this entire revision, including its
verifier source, proof modules, signed examples and toolchain. Run the
following commands at the repository root to reproduce its source
theorem in a separate directory.

```sh
mkdir -p build/proof-e93dc658
git archive e93dc658776461b385918cf1ee5e535a7bd10746 | tar -x -C build/proof-e93dc658
cd build/proof-e93dc658/lean
lake build RegScript.CSourceProgramReceipt RegScript.Tests
lake env leanchecker --fresh RegScript.CSourceProgramReceipt
```

Suppose a wallet will accept a spend only if it carries a signature from
a key with a particular hash. In Lean you can prove that rule for the
program once, with the hash still a variable. The wallet then chooses a
key hash without having to repeat the proof.

Why prove this about the Lean model when a node runs C? For every program
and witness, the source model of the handwritten verifier agrees with the
specification on acceptance, work spent and work remaining. Under the theorem’s
workspace and host assumptions, that lets you use the program proof for
the optimized interpreter. The [historical wallet walkthrough](../web/proving-safety.html#handwritten-verifier)
shows how the theorem applies to a spend at this revision.

## A reusable Miniscript-style safety theorem

> **Historical walkthrough.** The following policy examples and
> handwritten C comparisons use the checkout above. For the release,
> skip to [the RV64 build](#checking-the-linked-rv64-helpers).

A wallet can ask five questions about any candidate script. State its
intended policy, what witnesses a signer or an observer can produce, the
signature rule, and the limits on work and witness size.
`Proof.StandardMiniscriptSafety` collects the five answers in one proof.

| Field | Guarantee |
| --- | --- |
| `implements` | A witness satisfies the policy if and only if the funded leaf accepts it. |
| `signed` | For Schnorr, refusing all witness-supplied transaction signatures makes the script fail. For SLH-DSA, acceptance entails verification of a witness signature by the independent SHA2-128s verifier. |
| `nonMalleable` | If the wallet can meet the policy, it can choose an honest, accepted witness for which the observer can supply only that same satisfaction. |
| `compatibleLocks` | Each structural path uses compatible units for absolute locks and for relative locks. Separate loop iterations may take different arms. |
| `resources` | All successes exit normally within the declared bounds on stream bytes and work. |

The signed key-hash template proves all five fields for **every 20-byte
HASH160**. Given a matching 32-byte key and a valid 64-byte signature on
the default transaction digest, the wallet concatenates them. The resulting
spend uses exactly 241 units. The malleability argument fixes the transaction,
leaf, control path and annex, and makes two cryptographic assumptions about
the observer after disclosure. The observer cannot supply another key with
that HASH160 or another valid signature for the revealed key and digest.
The authenticated-input theorem uses the real signature digest and funded
budget and checks the complete serialized witness against the physical
limit. [Leaf certificate](RegScript/MiniscriptSafety.lean) ·
[Authenticated-input certificate](RegScript/HostSafety.lean) ·
[Checked example](RegScript/SignedSafetyDemo.lean)

To use the result for another wallet operation, let `safe` be the proof of
the contract and `hw` a proof that a stream meets the policy. Then
`safe.policy_has_signature hw` gives the existence of a signature in that
stream which verifies for a transaction digest. The corollary applies to
any certified program without unfolding its bytecode.

These are RegScript counterparts of policy soundness and completeness,
Miniscript’s signature requirement (`s`), non-malleable satisfaction
(`m`), compatible timelocks (`k`) and spending bounds. Bitcoin Script
fragment typing, dissatisfactions and Bitcoin relay limits are separate
properties specified for P2WSH and Tapscript. [BIP 379](https://bips.dev/379/) ·
[Miniscript reference](https://bitcoin.sipa.be/miniscript/)

## Does the SLH-DSA signature bind the transaction digest?

`Host.slhInput_unique_message` follows every accepted spend
of the 199-byte verifier, for every 32-byte key commitment. It recovers the
actual input's default TapSighash at the initial site and the intermediate
VM state that hashes that message with the signature randomizer and the
committed Pure header. With SHA-256, stream and budget held fixed, only
that one SIGHASH result can affect the leaf's execution.
[Host dataflow](RegScript/SLHTransaction.lean) ·
[Context independence](RegScript/SLHSighashOnly.lean)

`SLH.accepted_computedRoot` follows those bytes through all fourteen FORS
trees, the 35 WOTS+ elements in each of seven XMSS layers, and the final
comparison with the public root. `SLH.requiresSignature` derives the
`signed` field of the wallet contract for any 32-byte public key under
the explicit hypothesis that its commitment has no second 128-byte opening. The underlying
`SLH.accepted_verifies` theorem either proves independent verification or
exhibits two distinct openings with the same SHA-256 hash. A wallet can
use that unconditional disjunction to reason about the computational
cost of finding a second opening.
[VM root proof](RegScript/SLHVerified.lean) ·
[Signature rule](RegScript/SLHAuthorization.lean)

`Host.slhSignature_binding` compares two accepted inputs using the same
public key and the same 7,856 signature bytes. The transactions, input
indices, paths, annexes and witness openings may differ. Either the actual
32-byte messages agree or the proof yields a concrete exceptional event in
the two runs. This may be a key-opening collision, an inner or truncated
outer message-hash collision, two different 30-byte challenges agreeing
on all 231 selected bits, a truncated hash collision in FORS or the
hypertree, or a WOTS+ chain returning to its starting signature block.
With identical streams, `Host.slhStream_binding` also covers arbitrary
committed headers and needs no key-opening exception.
[Two-spend proof](RegScript/SLHSpends.lean) ·
[Two-message reduction](RegScript/SLHBinding.lean) ·
[Checked example](RegScript/SLHSafetyDemo.lean)

## Build and try a symbolic proof

In the historical checkout above, run `lake build` in its `lean/` directory. The library
uses Lean's standard distribution. In a Lean file, import `RegScript`. For
example, this proves the policy for **every four-byte commitment**. The witness
is 32 bytes and the hash comparison uses the first four bytes of SHA-256.

```lean
import RegScript
open RegScript

example (ctx : VM.Context) (h : Vector UInt8 4) (funds : Bytes → Nat) :
    Proof.Implements {ctx with sha256 := Hash.sha256}
      (VM.hashlock 32 4 h.toArray.toList) funds
      (fun w => w.length = 32 ∧ 8 ≤ funds w ∧
        (Hash.sha256 w).take 4 = h.toArray.toList) := by
  simpa [VM.blocks] using VM.hashlock32_implements ctx 32 h funds
```

Here `Implements` quantifies over all streams, including empty, short, and
overlong ones. Instantiating `h` with a particular digest specializes the
same proof. The equality describes precisely the commitment that a four-byte
hash enforces. [Interactive walkthrough](https://jeremyrubin.github.io/regscript/proving-safety.html) ·
[Checked example](RegScript/SafetyDemo.lean) · [Hashlock proof](RegScript/Hashlock.lean)

## Prove a property of your own bytes

1. Write the program as bytes. Leave any template parameters as variables.
   State the claim you want to prove. An exact policy says which witnesses
   pass. A necessary condition says what must hold whenever a witness passes.
2. Apply `Proof.leafVC_iff` to replace the execution claim with the checks
   you need to prove. Evaluate `Wire.scan` on the program. For a template,
   show the scan result for every allowed parameter, including literal bytes
   that match reserved opcode values.
3. Prove the checks for each instruction. Use `codeVC_append` to join
   sequences and `repeat_invariant` to reason about an arbitrary iteration.
   Account for rejection, success during the scan, and normal return with
   the expected work balance.
4. Use `Host.checkInput` and `Proof.inputVC_iff` to make a claim about
   spending an output. These checks include the P2MR commitment and
   control path, witness encoding and size, and the transaction digest.

A seven-byte program that reads and checks each loop ordinal has a short
proof over arbitrary streams and budgets. The signed key-hash example uses
the same rules for an entire transaction input.
[Raw loop proof](RegScript/OrdinalExample.lean) ·
[Verification conditions](RegScript/Proof.lean) ·
[Signed input proof](RegScript/HostSigned.lean)

## What the theorems establish

| Theorem | Claim |
| --- | --- |
| `Proof.inputVC_iff` | For every register witness, transaction, and predicate on the result, the verification conditions are equivalent to that predicate on validation. |
| `Host.signedInput_accepts_iff` | For any 20-byte key hash on any authenticated path within the witness limit, acceptance is equivalent to an exact 96-byte stream, a matching HASH160, and a valid secp256k1 signature on the derived transaction digest. |
| `Host.signedInput_iff` | Every such successful spend consumes exactly 241 work units. |
| `Wallet.alternative_signed` | At fixed transaction context, two distinct satisfying streams reveal either different keys with the same HASH160 or two distinct valid signatures for the same key and message. |
| `Wallet.signed_nonMalleable` | The signed stream is unique among the streams a third party can supply, under the theorem's explicit key and signature availability hypotheses. |
| `Bounds.accepted_dispatches` | The program bytes give an upper bound on the instruction count of every accepted execution. The interpreter also charges operand-dependent work during execution. |

## Validation boundary

The semantics target the published register leaf and both of its curve
instructions from revision `a597adfb`. A scalar `SIGSITE` selects a site
by value. `SIGSITE here` selects the expanded instruction index, and
`SIGSITE here rN` also saves it as four big-endian bytes for later reuse.
The transaction entry point takes a decoded spending transaction with the
spent output for each input. It checks
one register input. The surrounding node supplies those UTXOs and enforces
transaction and block validity, including finality. Following BIP 360 PR
2388, an authenticated single-leaf output runs the same scan and execution
rules as any deeper leaf. A structural `SUCCESS` marker is an explicit
outcome that a wallet proof must account for. [Depth-zero proposal](https://github.com/bitcoin/bips/pull/2388) ·
[Register Script](../register-script.md) · [Curve instructions](../register-curves.md)

Lean checks these proofs against the executable semantics in this package.
Conformance vectors exercise the proposal's independent interpreters.
For handwritten C, a separate CBMC harness checks the actual work-budget
debit against C extracted from a Lean theorem. It covers every 64-bit
charge and every pair of 32-bit counters whose sum fits in 32 bits.
An exact-budget charge succeeds and leaves zero. An excessive charge
fails with the machine unchanged. A second check runs the public C
`rs_verify` on the seven-byte ordinal loop for all stream lengths from
0 through 4,000,000 and all byte values. With the fixed authenticated
control block and an allocated memory workspace, both VMs accept
exactly `00 01`, spend eight units and leave 832.
The opcode suite compares full logical states across all 51 assigned
operations and checks symbolic families of decoded C handlers against
Lean. It includes shared operand and destination routines, arithmetic,
hash and signature callbacks, timelocks, and control frames. The proof
notes give each family's input domain and outstanding composition
obligations.
[C proof sources and reproduction commands](../interpreter/proofs/README.md)

Hash and signature verification are concrete functions in
`Host.checkInput`. Computational security assumptions such as resistance
to finding second preimages belong in the protocol claim that uses them.

### Two executable Lean validators

`Walker.checkInput_eq` proves that the raw byte walker and the reference
validator are equal as functions on every transaction, input index and
witness. At the leaf boundary, `Walker.evalLeaf_eq` also quantifies over
every context and starting budget. The result distinguishes rejection,
success markers, and ordinary success with the exact remaining work.
[Public definitions and proofs](RegScript/WalkerEquivalence.lean)

```lean
import RegScript
open RegScript

example : Walker.checkInput = Host.checkInput := Walker.checkInput_eq
#print axioms RegScript.Walker.ordinalReceipt
```

The byte walker preflights both IF arms and each REPEAT body. During execution
it keeps a stack of pending byte ranges and visits only the selected arm.
`Walker.run_range_eq` relates that stack to the reference instruction tree
from **any machine state and with any pending continuation**. The repeat
case proves that visiting one ordinal at a time gives the same result as
folding the reference body over all the ordinals. SIGSITE HERE and SAVE
resolve the instruction offset against the original bytes, including
the active ordinals of nested loops.
[Preflight](RegScript/Preflight.lean) · [Execution proof](RegScript/WalkerCorrect.lean) · [Site lookup](RegScript/WireLayout.lean)

For a spending example, the seven bytes `50 02 04 00 01 c0 30` encode
`REPEAT 1 { READ r0 1; VERIFY_EQUAL r0 i }`. Each iteration consumes one
witness byte and checks it against the current ordinal. The two dispatches
and one comparison cost three units per visit. Entering the loop costs two.
For the depth-one control block used in the native ordinal check, the
authenticated public input accepts exactly `00 01`, spends eight units,
and leaves 832. `Walker.ordinalReceipt` proves this for every stream.
The template theorem covers every count byte, admissible control path and
optional annex. For count `n ≥ 2`, it requires exactly the bytes
`0, …, n − 1` and charges `2 + 3n` within the host witness limit.
Counts zero and one reject.
[Public receipt](RegScript/WalkerOrdinal.lean) · [Template proof](RegScript/OrdinalSpend.lean)

The walker has its own implementations of READ and VERIFY_EQUAL, the two
ordinary operations in this example. The validators share the logical
machine representation, most other opcode bodies, final-state checks,
transaction preparation, and cryptographic functions. The equality lets
a proof about the public result transfer with `rw [Walker.checkInput_eq]`.
[Opcode agreement](RegScript/WalkerStep.lean) · [READ and VERIFY_EQUAL](RegScript/WalkerAtom.lean)

### Relating a VM with a different state representation

`Refinement.evalLeaf_eq` proves equality of two leaf evaluators as
functions of the transaction context, program bytes, witness and budget.
Its instruction hypothesis quantifies over each decoded instruction in
its execution frame and each pair of related states. Both steps must
reject together or return related successor states. For example, the
unread portion of a C byte span can represent a Lean list. A successful
read must leave the same suffix for the next instruction.

The theorem also requires agreement on scanning, initialization and the
final result. Without the last requirement, two VMs with identical opcode
handlers could disagree on an empty program with one unused witness byte.
Wire-level equality covers malformed input, early success markers and
the work left on normal success. `evalLeaf_eq_of_input` gives the same
conclusion on a single input with a representable budget.
[Leaf equivalence](RegScript/Refinement.lean)

`Refinement.instrAgrees_of_controlLaws` reduces the instruction
hypothesis to ordinary opcode steps, work debits, condition reads and
the candidate's rules for selecting branches and executing repeats.
Induction then covers arbitrarily nested decoded programs with the
correct ordinal on each iteration. Given proofs of these obligations,
the leaf equality follows in one Lean expression.

```lean
exact RegScript.Refinement.evalLeaf_eq vm R scan initial
  (RegScript.Refinement.instrAgrees_of_controlLaws R vm.step laws) finish
```

As an unconditional example,
`Bounds.erase_countInstr` and `Bounds.erase_countLeaf` show that the
dispatch-counting Lean evaluator gives the VM result for every
instruction and every wire program after erasing the counter.
[Control-flow proof](RegScript/ControlRefinement.lean) · [Counted evaluator](RegScript/Bounds.lean)

### Handwritten `rs_verify`

`Native.verifyEnvelope_eq` is the public theorem for the native-shaped
Lean evaluator. It quantifies over all transactions, input indices and
witness-item lists. Its receipt records acceptance, work spent and work
remaining at every RegScript path depth. The scanner and executor use
absolute byte offsets, saved frame boundaries and active ordinals.
`Native.Execute.run_program` also compares the full logical machine for
any initial state and admitted program.
[Public receipt](RegScript/NativeReceipt.lean) · [Execution proof](RegScript/NativeExecuteCorrect.lean)

Run the end-to-end template checks from a separate checkout of the
[flat verifier at `6a733798`](../interpreter/proofs/README.md#historical-opcode-coverage).
That revision contains both the C entry point and its symbolic harnesses.

~~~sh
sh interpreter/proofs/check_literal_receipt.sh
sh interpreter/proofs/check_literal_receipt.sh --other-lengths
sh interpreter/proofs/check_sighash_receipt.sh
~~~

The program reads two bytes into register 0 and compares them with a
public two-byte literal. The kernel-checked C certificate quantifies
over both the literal and the two-byte witness at depths zero and one.
A match spends three units, leaving 709 at depth zero and 837 at depth one.
A mismatch rejects with zeroed counters. A companion CBMC/Z3 check
covers the other stream lengths through 4,000,000 at both depths. Lean proves the
acceptance condition for every witness stream and budget.
[Literal theorem](RegScript/CLiteralReceipt.lean)

The updated SIGHASH template compares the digest in register 0 with a
32-byte literal. With an authenticated leaf at depth zero or one, an empty
stream and successful allocation, it accepts exactly when the operand
specifies an assigned literal type and the callback returns that literal.
Register sources fail because the registers start empty. The callback
receives the resolved type and position zero with `CODEPOSITION` (the
first instruction), or `UINT32_MAX` without it. Acceptance spends 31
and leaves 793 at depth zero or 921 at depth one.

Lean checks the transaction receipt. Native replay covers all 256 operand
bytes at both depths with matching, mismatching and failed callbacks.
The full symbolic C receipt check remains pending.
[SIGHASH theorem](RegScript/CSighashReceipt.lean)

**Every program and every witness stream** are covered by
`RegScript.CSource.ProgramReceipt.verifier_eq`. The verifier receives a
transaction, an input index and the entire witness as a list of byte
strings. In a RegScript spend the program is the second item and the stream
is the first. Any two byte strings can occupy those positions, and malformed
lists also have a specified result.

The theorem compares the public receipt from the source model of handwritten
`rs_verify` with the receipt prescribed by `Host.checkInput`. It assumes
backed input spans, a fully resident workspace, successful cleanup, matching
host services and a 32- or 64-bit `size_t`.
[Public equivalence theorem](https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceProgramReceipt.lean) ·
[Witness layout](RegScript/HostLeaf.lean)

To specialize the function equality to any witness, apply it to the three
arguments. Here `resident` proves the workspace has room for its cells.

```lean
open RegScript.CSource in
example (r : MixedReceipt.Resources σ) (s : Verify.Scratch) (tx : RegScript.Host.Tx)
    (i : UInt32) (w : List RegScript.Bytes) (resident : Dest.Resident r.layout r.memory) :
    ProgramReceipt.verifyInput r s 64 tx i w =
      RegScript.Native.Receipt.ofLeaf (RegScript.Host.workBudget (RegScript.Host.witnessSize w))
        (RegScript.Host.checkInput tx i w) := by
  rw [ProgramReceipt.verifier_eq r s 64 (Or.inr rfl) resident]
```

The source-linked proofs use Clang to read the production C declarations during
Lean elaboration. In the public `rs_verify` entry point, `Funding.physical_eq`
proves the exact serialized witness size on 32-bit and 64-bit targets.
`Admission.prepareCall_eq` proves which witnesses reach authentication and
which program, control block and annex the host receives. Both results cover
every witness-item list, including depth zero and malformed inputs.
[Witness size](RegScript/CSourceFunding.lean) · [Authentication arguments](RegScript/CSourceAdmission.lean)

The source-linked preflight proof covers every program within the witness
limit, including malformed byte strings, success markers and nested IFs
and REPEATs. It runs the imported reader and walker over the physical
frame array and proves that the unbounded loop terminates with the exact
preflight tag and preserves the VM payload. An early exit discards its
local cursor. The public verifier uses this pass before executing a
successfully decoded program.
[Scan theorem](RegScript/CSourceScanPass.lean) · [Public verifier](RegScript/CSourceVerifiedPasses.lean)

After preflight accepts a program for execution, its framing proves that
every reachable instruction has a checked handler. The proof also covers
the unchosen IF arm and each nested REPEAT body. Each successful step
relates the physical reader, cells, work counters, digest cache, curve
descriptor and control frames to the next specification state. The stack
proof, for example, shows why TAKE may reuse a released cell for its
destination and still write the original bytes. SIGSITE HERE and SAVE use
the layout walk and the active loop ordinals.
[Opcode coverage](https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceProgramCoverage.lean) · [Step simulation](https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceProgramSimulation.lean) · [Stack aliasing](RegScript/CSourcePolicyStackAt.lean)

The depth-zero regression executes 24 instructions. Each of four loop
iterations takes an IF arm, pushes a byte onto the alternate stack,
moves it to the main stack, takes it into a register, and saves its
signing site. The last site must be 23 and the copied byte must be
`0x78`. Lean and the C test return 61 spent and 771 remaining. Changing
the witness byte to `0x79` gives a rejected receipt with zero counters.
[Checked demo](https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CSourceProgramReceiptDemo.lean) · [Native regression](../interpreter/conformance.py)

The termination proof composes those steps into one finite run of the
source driver, even when loops execute more instructions than there are
program bytes. The wire and work limits come from RegScript. The theorem
models backed input spans, physical cells of width 520, the reference
digest-chain fallback and successful workspace cleanup. External storage
can report a cleanup failure that changes the public result. The proof
covers the imported C subset and its modeled callbacks. Compiler code
generation and cryptographic library internals remain in the trust boundary.
[Execution driver](RegScript/CSourceExecutionProof.lean) · [Workspace cleanup](RegScript/CSourceWorkspaceFinish.lean)

### Curve provider assumption

The release verifier obtains explicit-domain validation and Schnorr
verdicts through the curve provider. `BIP340SCHNORRVERIFY` compares
a successful reply with the literal expectation or the exact
eight-byte predicate word in a register. A provider failure aborts
even if the expected verdict is false. Neither form writes a result.
The proof checks the selected curve, the ordered key, signature and
message spans, their required lengths and the work charge.
[Provider contract and handler proofs](RegScript/CSourceCurves.lean) ·
[Release comparison](RegScript/ReleasePolicy.lean) ·
[Physical signature action](RegScript/CSource/Physical/Policy.lean)

The following adapter proofs concern the historical flat leaf, which
wrote a Script Boolean. `NativeCurves.implements` checks how its
native adapters select and call libsecp256k1 for secp256k1, the P-521 backend,
or the explicit-domain equation. The hypotheses cover curve opening,
successful resource operations and the three backends' verdicts. This
includes handwritten arithmetic for explicit curves. The composed theorem
`NativeCurves.loadThenCheck_eq` runs LOADCURVE followed by BIP340SCHNORR
using the installed descriptor and both dispatch charges. It proves that
any decoded suffix receives the same VM state, with operand and destination
helpers interpreted by their VM operations. For a small explicit domain,
`NativeResidentCurves.pair_word_eq` reads both instructions from one
program span, carries the selected descriptor into the native verifier
and writes the Boolean verdict back to the resident workspace. It proves
the domain verdict from the generated kernel. For the selected valid
domain, the signature proof assumes successful preparation and the
correct equation verdict.
[Physical curve-pair proof](RegScript/CNativeResidentCurves.lean)

The optional `NativeHashChain.faithful` theorem verifies the
`rs_openssl_chain` accelerator's prefix hashing, counter encoding, loop
bounds and output under the SHA-256 Init, Update and Final contract.
[OpenSSL chain adapter](https://github.com/JeremyRubin/regscript/blob/e93dc658776461b385918cf1ee5e535a7bd10746/lean/RegScript/CNativeHashChain.lean)

From the historical checkout’s `lean/` directory, run
`lake build RegScript.CNativeResidentCurves RegScript.CNativeHashChain` with
the libcrypto and libsecp256k1 development headers available through pkg-config. The default handler proof
builds with Lean and a host C11 Clang toolchain.
[Native adapter theorem](RegScript/CNativeCurveAdapter.lean)

### Checking the linked RV64 helpers

The release build checks the [33 helper images](PROOF_TRUST.md#linked-rv64-helpers)
and the [committed verifier image](PROOF_TRUST.md#linked-rv64-verifier)
without a cross compiler. To reproduce the [first two images](RegScript/RVImage.lean),
[additional leaves](RegScript/RVLeaves.lean) and
[callers with their callees](RegScript/RVLinkedImages.lean) from the committed C,
use Clang 21.1.8 and LLD 21 with RISC-V support. From `lean/` run

```sh
python3 -B check_rv64.py --check
lake build RegScript.Release
```

The verifier link includes [four RV64 memory routines](../interpreter/rv64/memory.S).
To inspect the flat image at its load address of `0x10000`, add
`--binary /tmp/regscript-rv64.bin` to the Python command. It contains
the verifier, portable Zstd decoder, read-only data, padding and
[memory instructions](sail/Libc/Words.lean). The four slots at
`0x40010` through `0x4001c` are reserved for external allocation
functions. The [Sail proofs](sail/README.md#how-does-a-memory-call-run)
check the code on both sides of these slots. Ordinary native builds
continue to link their platform library.

After an intentional change, omit `--check` to regenerate the helper
byte lists and [current verifier digest](RegScript/RV/Verifier/current.sha256).
This also regenerates the instruction words and read-only data in
[Image.lean](RegScript/RV/Verifier/Image.lean).
Inspect the changed instructions and recheck the proofs before
committing. Keep compiler-specific rewrites in a separate definition
and [prove agreement with the corresponding model](PROOF_TRUST.md#linked-rv64-helpers).

For an independent execution check, run
`python3 -B check_rv64_execution.py` with `unicorn==2.1.4` installed.
The tests run both verifier entries through return with mock services.
They compare the verdict and full receipt for retired headers, completed
Schnorr checks and callback failure. On the funded path, the same call
from page 64 to a routine on page zero succeeds or fails depending on
the supplied page lifetimes. The test starts after decompression.
The tests also exercise every linked helper and run the four memory
entries directly, including overlapping moves, zero-length calls and a
comparison that first differs at the last byte. The fixed-path checks compare
ordered memory accesses and preserved registers and require a case
reaching the stated instruction bound. The literal emitter tests compare
the inlined copies with separate executions of `copy_literals`, including
callback arguments, slot reuse and tentative writes after failure.
The [mutation tests](check_source_changes.py)
check that altered instructions break the expected proofs.

The [Sail checks](sail/README.md#extended-verifier) compare decoding,
encoding and execution on the RV64IM profile. All three CheckSail
files use the release and linked image in this checkout. The earlier
[`e93dc658` C-source comparison](#reproduce-the-previous-complete-c-source-theorem)
uses its own source tree and has no role in the RV64 build.

From `lean/`, choose a fresh output directory. The first run fetches
the pinned Sail model and requires network access.

```sh
python3 -B check_rv64.py --check
lake exe generate_c --check
lake build RegScript.Release
python3 -B sail/check.py --output ../build/sail-replay
export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/../build/sail-replay"
lean --tstack=400000 -DwarningAsError=true CheckSailImage.lean
lean -j1 --tstack=400000 -DwarningAsError=true -DElab.async=false \
  -o ../build/sail-replay/CheckSailRelease.olean CheckSailRelease.lean
lean -j1 --tstack=400000 -DwarningAsError=true -DElab.async=false \
  -o ../build/sail-replay/CheckSailStandalone.olean CheckSailStandalone.lean
lean -j1 --tstack=400000 -DwarningAsError=true -DElab.async=false HeadlineRV64.lean
```

Read [`HeadlineRV64`](HeadlineRV64.lean) for the four comparisons.
Given the required layout and host replies, the verifier returns the
expected verdict, optional receipt and pooled balance. The linked run
uses resident memory. The host supplies authentication, transaction
spans, cryptographic services and any P2 read check. The [decoder
proofs](CheckSailImage.lean) check separate linked entry points.
The [transaction proof](RegScript/CSource/Public/ActivePool.lean)
handles admission and settlement across inputs in the source model.

### Generating the verifier and compact decoder

Find the marked region in [`GenerateC.lean`](GenerateC.lean) and edit
the corresponding Lean program. For example, edit
[`WalkControl.lean`](RegScript/WalkControl.lean) to change the walker,
[`HashPricing.lean`](RegScript/HashPricing.lean) to change a hash charge,
or [`BlockPrograms.lean`](RegScript/BlockPrograms.lean) to change the
decoder tables. Run these commands from `lean/`.

```sh
lake exe generate_c
lake build
python3 -B check_source_changes.py
```

Commit the generated functions with the program changes. The native
build uses these sources directly and needs no Lean runtime. Use
`lake exe generate_c --check` to check for stale
output without writing files. The [generator](GenerateC.lean)
builds independently of any C imports, so a change to the program
can be printed before the round-trip proofs succeed.

When adding or moving a Clang import, list the module that reads the
file in the appropriate library's `roots` in `lean/lakefile.toml`.
Its `needs` list should cover the C source and included files. For
example, `BankSource` and `BankStorageSource` both depend on
[`memory.c`](../interpreter/memory.c) through `RegScriptDeclaredSource`. This lets Lake
invalidate the imported trees after a C-only edit.

### Fixed-width curve extraction

The native domain validator uses the generated kernel for all six fields
of explicit curves of widths one through four bytes. The Lean theorem
covers every descriptor of those widths, including truncated, overlong,
and invalid inputs. The affine-equation check proves that its products
and additions fit in 64 bits before each modular reduction. Two further exports cover full-width P-521
coordinates using nine 64-bit limbs. They test the field range and select
the even representative of a canonical y coordinate, one limb per call.
[Word-sized domain proof](RegScript/CurveWord.lean) · [Source decoder](RegScript/CNativeCurveAdapter.lean) · [P-521 range proof](RegScript/CurveP521.lean) · [P-521 even-y proof](RegScript/CurveP521Limb.lean)

For wide explicit loads and all explicit signature checks, the C driver
uses up to seventeen 32-bit limbs. The extracted kernels prove the exact
multiply-add, biased subtraction and low-digit Montgomery cancellation
operations. The C driver manages the limb arrays, modular reduction,
exponentiation, inversion and Jacobian equation. The adapter theorem
treats the verdicts of that driver as hypotheses.
[Limb proofs](RegScript/CurveLimb.lean) · [Fixed-capacity driver](../interpreter/explicit_curve.c)

The runtime arguments and results are `UInt8`, `UInt32` and `UInt64`.
The mathematical specifications use unbounded integers and byte lists.
The generator packages the C backend's scalar bodies and the inline
operations they call. The release check inspects the optimized call graph
for allocation, globals and external calls, then compares results with
OpenSSL. Run it from the repository root with
`sh interpreter/proofs/check_curve_extraction.sh`.
[C artifact and regeneration commands](../interpreter/README.md#building-and-testing)

## Reproduce the historical signed-spend checks

Run these in the `lean/` directory of revision `e93dc658`, after
extracting it as shown above.

```sh
lake build
python3 check_curve_receipts.py
python3 check_slh.py
python3 check_spends.py
```

The default build checks the proofs, scanner boundaries, opcode results,
hash vectors, signature hash modes, and transaction acceptance tests. The
spend replay runs the tree, walker and native receipt models on 41 signed
fixtures and checks their remaining work against the reference receipts.
For the depth-zero signed key-hash spend it also checks that omitting
the signature or substituting an uncommitted success marker fails.
The SLH checks cover the NIST ACVP fixtures and two Bitcoin spends.
Incrementing the spending transaction’s locktime changes its real digest
and causes both the independent SLH verifier and the host to reject its
existing signature. The Pages build also checks that two roles in a shared
routine require distinct signatures.

## Compile the VM to C and measure verification

The [standalone benchmark](Benchmark.lean) builds the `0xda` verifier
through Lean’s C backend and links it with the Lean runtime. It uses
the active reader and the model’s SHA and Schnorr functions. Neither
standalone driver has a transaction callback, so executing TXGET or
LOADPATH fails. Preflight still frames these operations in skipped
branches. Use [`bench_modes.py`](bench_modes.py) for authenticated
transaction access. Run these commands at the repository root.

```sh
(cd lean && lake build regscript_bench)
ls lean/.lake/build/ir/Benchmark.c
ls lean/.lake/build/bin/regscript_bench
python3 -B lean/bench_vm.py
```

The Python command builds both native binaries and checks their results
against the Python reference receipts. The handwritten C target requires
`make`, a C compiler, and `pkg-config` entries for `libcrypto` and
`libsecp256k1`. The C files produced by Lake and the binaries live in
ignored build directories. [Lean's compilation model](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/)

Each timing covers one scan and one execution of the same program and
witness. Both implementations receive the same precomputed default
transaction digest. File I/O, process startup, P2MR authentication and
transaction hashing are outside the timer. C uses its public `rs_verify`
entry point, including witness framing and budget calculation, with a
reused in-memory workspace. Lean runs the corresponding standalone
entry point with the same witness. Each process warms up once and checks
acceptance and remaining work on every iteration. Before timing, both
drivers must reject the SLH signature with its last authentication
byte changed and a program that requires transaction access. The
workloads include both SHRINCS templates and the 157-byte FIPS verifier.

The runner calibrates iterations independently for each implementation
and alternates which implementation runs first in each paired batch.
The current nested-loop and hashlock cases consume 420 and 10 ticks,
respectively, including two ticks per program for entry.

### Original Apple M4 comparison at `e9de36cd`

Median time per leaf verification on an Apple M4 MacBook Air running
macOS 15.7.3. Both VMs were compiled with Clang 22.1.4 at `-O3`. The
reference C build used OpenSSL 3.6.2 and libsecp256k1 0.6.0. Each median
covers nine batches with a 300 ms calibration target.

| Workload | Dispatches | Work | Lean-generated C | Handwritten C | Time ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nested ordinal reads and comparisons | 273 | 418 | 71.74 µs | 4.82 µs | 14.9× |
| SHA-256 hashlock | 3 | 8 | 6.12 µs | 0.151 µs | 40.6× |
| Signed Schnorr key hash, earlier signature tariff | 8 | 91 | 4.405 ms | 29.51 µs | 149× |
| Unpadded SLH-DSA-SHA2-128s | 871 | 5,880 | 39.84 ms | 197.88 µs | 201× |

The nested loops perform 128 reads and ordinal comparisons without a
hash or signature check. For SLH, both implementations accept the
7,984-byte stream with 2,913 work units remaining. Lean executes its
pure SHA-256 over lists of bytes. The C interpreter hashes spans with
OpenSSL and reuses prepared SHA-256 prefix state across WOTS+ chain
rounds. In a separate three-second macOS `sample` profile, 517 of 1,289
samples inside the Lean evaluator included its SHA-256 function. List
length and list reversal were the two most frequent top-of-stack functions
on the evaluator thread (224 and 167 samples). Those counts can overlap
the SHA-256 samples.

The default command uses the system C toolchain and the interpreter's
usual flags. To reproduce the matched compiler settings on macOS, use
a separate C build directory.

```sh
lean_prefix=$(cd lean && lean --print-prefix)
sdk=$(xcrun --sdk macosx --show-sdk-path)
CC="$lean_prefix/bin/clang" \
CFLAGS="-O3 -DNDEBUG -isystem $lean_prefix/include/clang -isysroot $sdk" \
BUILD=../build/benchmark-clang22 \
python3 -B lean/bench_vm.py --samples 9 --target-ms 300
```

### Tuning the extracted VM

Three Lean equality theorems let the compiler substitute faster
implementations. `Machine.read` splits at the requested byte count and
can stop there, even with a long witness still unread. Hash padding builds
an array directly, and the word loader combines four bytes with fixed
shifts in the selected byte order. The equalities cover arbitrary inputs.
Existing script proofs continue to use the original definitions.
[Witness read](RegScript/Common.lean) · [Hash functions](RegScript/Hash.lean)

On the same M4, two runs compared `e9de36cd` with the three changes
at `9da52c0d`. Each run interleaved 11 batches per binary with a 300 ms
calibration target. Both revisions used the same spend and checked the
same remaining work on every iteration.

| Workload | Run 1, original → tuned | Run 2, original → tuned | Speedup, runs 1 and 2 |
| --- | ---: | ---: | ---: |
| Nested ordinal reads and comparisons | 52.22 → 34.76 µs | 43.42 → 31.65 µs | 1.50×, 1.37× |
| SHA-256 hashlock | 8.49 → 8.23 µs | 4.30 → 3.70 µs | 1.03×, 1.16× |
| Signed Schnorr key hash | 6.20 → 6.73 ms | 2.94 → 2.98 ms | 0.92×, 0.99× |
| Unpadded SLH-DSA-SHA2-128s | 30.34 → 21.57 ms | 25.40 → 15.62 ms | 1.41×, 1.63× |

A separate 11-batch run paired the tuned VM directly with the handwritten
C build described above. The SLH medians in that run were 29.23 ms
and 209.92 µs respectively (139×). Absolute timings varied between
runs. Each ratio uses medians from its own paired run.

The next SLH-specific optimization to measure is reusing SHA-256 state
after hashing the common prefix of a WOTS+ chain. A Lean implementation
can prove that continuing from the saved state gives the one-shot digest
for each suffix, then reuse the same benchmark and script proofs.
[Handwritten C chain implementation](../interpreter/openssl_hash.c)

To repeat a before/after comparison, build `regscript_bench` in a
checkout of the baseline revision. Pass that executable to the runner
from the checkout being measured.

```sh
python3 -B lean/bench_vm.py --baseline /path/to/baseline/lean/.lake/build/bin/regscript_bench \
    --samples 11 --target-ms 300
```
