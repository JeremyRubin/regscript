# Replaying a proof after the verifier moves

This experiment uses [the 11,293-word verifier](https://github.com/JeremyRubin/regscript/tree/6a7337985f23d0e1b975a54a7aa93aa19fca4c2d).
Its instruction addresses and stack layouts predate the release-only
[9,313-word link](../../lean/sail/README.md#which-image-is-checked).

Can debug information help find a proof site in an optimized binary
without making the debug information part of the proof? This experiment
moves a caller and its byte reader in the packed RV64 verifier. The
same Lean theorems check both links. No release C or optimizer flags
change.

| Word index or count | Release | Reordered |
| --- | ---: | ---: |
| Instructions | 11,293 | 11,293 |
| Direct call pairs | 340 | 340 |
| Tail transfer pairs | 12 | 12 |
| `walk_step` entry | 1744 | 1965 |
| `batch_visit` entry | 2763 | 191 |
| ID argument setup | 2799 | 227 |
| Call to `rs_byte` | 2801 | 229 |
| `rs_byte` entry | 3216 | 179 |
| Call displacement in bytes | +1660 | −200 |
| Invalid ID branch destination | 2918 | 346 |

[The hint extractor](hints.py) first reproduces the committed image.
It builds a second ELF with line tables and retained relocations and
requires its loadable bytes to match. With `--relink`, it moves
`rs_byte` and `batch_visit` just after the three public wrappers. It
checks that link against its own build without debug information.
DWARF identifies the caller. The relocation records propose offsets
and destinations. Only numbers and Booleans are interpolated into
the Lean proposal.

[Checked.lean](Checked.lean) requires the complete list of AUIPC
instructions and their successors to match the proposed pairs in
order. It checks every target with the decoded signed immediates,
checks the reader body at the proposed location and verifies the
instructions on either side of the call. Unexpected uses of AUIPC
would require a new rule. Symbol names have no role in these checks.

[SailCall.lean](SailCall.lean) proves the two-instruction Sail
transition for every listed transfer. This stops at the target.
It also proves the [batch ID decision](../../lean/sail/README.md#how-does-packed-batch-dispatch-use-a-reader)
through the reader, bounds test and terminal returns. The entry proof
covers `0x5c`, `0x5d` and the RESTORE guard for `0x5e`. For valid IDs
both layouts check the descriptor and arity branches for
[scan](../../lean/sail/BatchScan.lean) and
[execution](../../lean/sail/BatchExecute.lean), including the inlined
dispatch debit, zero-budget return and RESTORE mask store.
The [scan status for all three headers](../../lean/sail/BatchHeader.lean)
agrees with `ReleaseControl.frame` from `batch_visit` entry.
Both links prove [BATCH scan status](../../lean/sail/BatchTotal.lean)
at the caller for rejection, a terminated list and a structural
marker. [Successful lists](../../lean/sail/BatchList.lean) also have
a suffix and instruction bound. The loop uses the checked
ULEB32 and span readers and the null-age path through `rs_cursor`.
The [walk proof](../../lean/sail/WalkScan.lean) starts before the
header read and returns through both frames. A continuing scan leaves
the reader at the exact suffix. This also tests an indirect jump.
The word at `0x1b084` holds `0x11ec8` in the release and `0x1223c`
after reordering. The proof checks each
word against its own image and reaches the same code relative to
`walk_step`. Both links also check all fourteen entries in the
[first packed switch](../../lean/sail/WalkSwitch.lean). For example,
high nibbles 8 and 15 both select the return at `0x11dc4` in the
release image and `0x12138` in the reordered image.
[Packed execution](../../lean/sail/WalkPacked.lean) reaches that
return after a successful debit. In scan mode,
[header routing](../../lean/sail/WalkPacked.lean) skips the balance
load, including for early markers.

Both links also check the [twelve entries of the packed operand
switch](../../lean/sail/WalkOperandSwitch.lean) and the
[16-byte width array](../../lean/sail/BaseFixed.lean) used by
`scan_base`. [Ordinary preflight](../../lean/sail/VerifierWalkBase.lean)
follows the caller through its return for all headers except POLICY
and `0x50`. [Packed preflight](../../lean/sail/WalkOperands.lean)
checks the same eleven base families and the immediate markers,
including the specialized HASH, SLICE, DIGITS, REDUCE and
VERIFY_EQUAL encodings. [Packed constants](../../lean/sail/WalkConstantScan.lean)
check both CompactSize calls and distinguish literals from escaped
IDs. The [successor](../../lean/sail/WalkOperand.lean) includes the
exact remaining wire range and continuation stack.

Both links check the [policy scanner](../../lean/sail/PolicyScan.lean)
for all 256 selectors, including its 47 jump-table targets, CompactSize
calls and fixed spans. The [packed effect proof](../../lean/sail/WalkEffectScan.lean)
also checks the caller's mask, kind table and implicit selector byte.
[Packed POLICY](../../lean/sail/WalkPolicyScan.lean) follows the
dispatcher through its return for all selectors. The bank scanner
moves relative to `walk_step` between these links. `bankSite` uses
a proposed destination. [The entry proof](../../lean/sail/WalkBankCode.lean)
checks the actual call pair, and separate instruction checks cover
the body, its reader calls and the return from `rs_cursor`.

Both links check a full REPEAT step, including the two linked
byte calls and the shared return. [Preflight](../../lean/sail/WalkLoopScan.lean)
uses one visit. [Execution](../../lean/sail/WalkLoopRun.lean) checks
both work charges, the ordinal reset and the 16-bit visit count.

At an exhausted range both links check the
[execution](../../lean/sail/WalkNative.lean) and
[preflight](../../lean/sail/WalkPreflight.lean) continuations,
including the adjacent IF arm, parent return and REPEAT back-edge.

[`packed_preflight`](../../lean/sail/VerifierPreflight.lean) uses
the first two proposed `walk_step` calls to locate both inlined
loops. Lean checks the [routine summary stores](../../lean/sail/WalkRoutineMeasure.lean),
the [preceding-row copy](../../lean/sail/WalkDirectoryCopy.lean)
and the [loop over descriptors](../../lean/sail/WalkDirectoryRun.lean).
The resulting classification includes early markers. The linked
[epilogue](../../lean/sail/WalkDirectoryReturn.lean) additionally
supports the early return proof given a saved caller frame.

[`span_preflight`](../../lean/sail/VerifierPreflight.lean) extends
the same proof back to the [body loop](../../lean/sail/WalkSpanStep.lean).
Both layouts check the inlined alias copy, two calls to the linked
`rs_take` and the [rejection path](../../lean/sail/WalkSpanReject.lean)
for a truncated body.

[`directory_code.preflight`](../../lean/sail/WalkDescriptorScan.lean)
also checks the [descriptor pass](../../lean/sail/WalkDescriptorLeading.lean).
The compiler peeled the first iteration. Both copies use the same
[four call sequences](../../lean/sail/WalkDescriptorCalls.lean).
Both layouts check each call, the first-width guard, the two return
mask formats and the rejection branches. This proof starts after the
bank table and derives the widths and arities from the reader.

Both layouts also check [header admission](../../lean/sail/WalkHeaderAdmission.lean)
from the initial reader, including the short and extended counts,
the optional contribution, the debit and both bank branches.
[`deque_preflight`](../../lean/sail/VerifierBankLayout.lean)
starts at the first instruction of `run_deque_program`. It composes
the [prologue](../../lean/sail/WalkDequeTransfer.lean), header,
[implicit stores](../../lean/sail/WalkLayoutDefault.lean) or
[declared bank loop](../../lean/sail/WalkExplicitRun.lean), descriptor
pass and scans. Both layouts check the transfers to the external
`memset` and the continuations from its [host contract](../../lean/sail/Link/Fill.lean).
The result stops at the caller on early return or just before execution.

[`deque_arena`](../../lean/sail/VerifierBankLayout.lean) extends this
proof to the [storage decision](../../lean/sail/WalkArenaSelect.lean).
Both layouts check the register clear, resident payload address,
allocator targets and arguments. [`deque_allocate`](../../lean/sail/VerifierBankLayout.lean)
checks return from either allocator. A null result writes the workspace
error and returns false. [Success](../../lean/sail/WalkArenaStorage.lean)
reaches cursor setup. The [host model](../../lean/sail/WalkArenaAllocation.lean)
covers allocator results on the mapped domain. Freshness of successful
allocations remains a host responsibility.

Both links check [`deque_main`](../../lean/sail/VerifierBankLayout.lean)
through the first execution call. The [empty main](../../lean/sail/WalkExecEmptyPaths.lean)
and [failed dispatch debit](../../lean/sail/WalkExecNoWork.lean) cases
include the transfer to `free` and the caller return. The standalone
proofs quantify over the interpreter services. The
[release specialization](../../lean/CheckSailRelease.lean) instantiates
them with the Lake build for the release image.

Both layouts also check the first funded dispatch, the
[return driver](../../lean/sail/WalkExecDriveRun.lean) from
`WALK_MORE` and the [routine push](../../lean/sail/BatchInvokeRun.lean)
from the end of argument processing. The driver may unwind multiple
suspended readers before reaching its next call. Both layouts check
the [zero-argument route](../../lean/sail/WalkExecNullary.lean) and
the [register writer branches](../../lean/sail/VerifierPayment.lean).
They also check the [full literal loop](../../lean/sail/WalkExecArgLoop.lean)
and [first literal call](../../lean/sail/VerifierFirstCall.lean) from
deque entry through cleanup or the next driver decision. The
[execution boundaries](../../lean/sail/README.md#how-far-does-a-routine-call-run)
describe the register relation and capacity assumptions.

[SailExec.lean](SailExec.lean) replays the call from `walk_step`
to `rs_policy_op` and its two reserved jump-table entries. The
handler calls the reader selected for each link. The [sequence
proof](../../lean/sail/WalkExecReservedList.lean) follows arbitrary
RES1 and RES2 pairs through budget exhaustion or the final stream
check. Both layouts compare the caller's return bit to the release
interpreter under the dispatch and ordinary effect laws. The
[release build](../../lean/CheckSailRelease.lean) proves both laws.

[SailTruth.lean](SailTruth.lean) checks the IF helper, its call
to `rs_source` and the constant tables on both links. The
[one-step proof](../../lean/sail/WalkExecBranchSource.lean)
compares every selector with the release action given matching
register and bank views. Both links bind the bank, slot and
register blocks used by the [source proof](../../lean/sail/SourceRead.lean).
The [nested control proof](../../lean/sail/WalkExecMeteredMain.lean)
uses a zero initial outer ordinal and checks entry, rewind and
final frame restoration. IF can select a different arm on each
visit using a literal, zero span or active ordinal. Both layouts
also instantiate [bank-conditioned main execution](../../lean/sail/WalkExecSourceRange.lean).
The [array example](../../lean/sail/WalkExecSourceExamples.lean)
checks a full wire program with fixed and loop-relative ages.
The same proof handles a missing fourth element and a loop-relative
read outside the loop. A [structural check](../../lean/sail/WalkExecControlBytes.lean)
produces these witnesses without expanding the loop visits.
The two images also check the shared [operand reader](../../lean/sail/SourceOperand.lean)
and the [VERIFY handler](../../lean/sail/ExecPolicyVerifyRun.lean).
The [VERIFY example](../../lean/sail/WalkExecVerifyExamples.lean)
tests every ordinal and accounts for both work and dispatches.
The [worked examples](../../lean/sail/README.md#how-far-does-execution-agree-with-the-release-interpreter)
show why work and dispatch counts differ.

Both images compare all five [receipt words](../../lean/sail/WalkExecResultWords.lean)
on success for this subset. The proposed transfers locate
`verify_input` and `rs_workspace_finish`. Lean checks the actual
pooled and deque call sites, [public entry](../../lean/sail/InputPrefixCall.lean),
[descriptor sizing](../../lean/sail/InputLoopCode.lean),
[annex selection](../../lean/sail/InputWitnessCode.lean),
[authentication gate](../../lean/sail/InputAuthCode.lean),
[machine setup](../../lean/sail/InputSetupCode.lean),
[program debit](../../lean/sail/InputDebit.lean) and [resident workspace
return](../../lean/sail/InputFinish.lean) in each link. Both images also
check the [MOVE transfers and dispatch target](../../lean/sail/PolicyDataCode.lean)
and [direct Zstd entry](../../lean/sail/ZstdEntry.lean).

On the release image the [kernel comparison](../../lean/CheckSailRelease.lean)
starts at the private `rs_verify_pooled` entry with a supplied tick balance.
The public `rs_verify_spend` host wrapper computes each input’s allowance
outside that proof. The comparison checks witness sizing, annex selection,
the authentication request and both host replies. It also covers
[early scan returns](../../lean/sail/WalkExecEarlyResult.lean) and
[unfunded dispatch](../../lean/sail/WalkExecSpent.lean) for any opcode.
The [program check](../../lean/sail/WalkExecProgramBytes.lean) identifies
covered mains without expanding loop iterations. The release proof
also follows [packed MOVEs](../../lean/sail/WalkExecFlowMain.lean)
through imported copies inside IF arms and REPEAT bodies.
[Examples](../../lean/sail/WalkExecFlowExamples.lean) check which
value a subsequent VERIFY sees after a branch or loop.
A null allocation or workspace error zeroes the balance and any
supplied output.
[`PooledPublic.execute`](../../lean/CheckSailRelease.lean) constructs
a connected execution through the imports when requested backing is
available. The relink experiment checks the individual segments in
both layouts. This public theorem uses the release layout.

For an arbitrary witness, [`scheduled_public`](../../lean/CheckSailRelease.lean)
uses the original item length for physical admission and the decoded
program for execution. It relates the registers and receipt to
`Scheduled.verify`. The host authenticates the witness and, for P2,
replays the execution reads. A negative reply can stop the verifier
before dispatch. `scheduled_source` also connects the observation
to the [source model](../../lean/RegScript/Scheduled.lean) under its
workspace availability assumption.

The [full-state proof](../../lean/sail/WalkExecAllRelease.lean)
connects local handler lemmas to the same public observation.
[Induction over a scanned range](../../lean/sail/WalkExecAllRange.lean)
accounts for every branch and loop visit, so each new handler only
proves one step from the funded cursor. The [coverage table](../../lean/sail/README.md#how-much-of-the-full-opcode-replay-is-linked)
lists the linked operations. With a service table at the release
width of 520 the same rules cover main and all admitted callees.
[Call depth](../../lean/sail/WalkExecAllRoutineSteps.lean) bounds
recursion, while [record count](../../lean/sail/WalkExecAllBatchReplay.lean)
bounds repeated calls after a return. A callee inherits the caller's
loop and IF depths and gets its own directory-based instruction offset.
For MOVE, all 16 destinations now have a linked step at width 520.
The [push case](../../lean/sail/WalkExecAllPushRun.lean) also proves
that later source reads observe the appended value. [Inline literals](../../lean/sail/WalkExecAllLiteralBody.lean)
and [assigned strings](../../lean/sail/WalkExecAllStringBody.lean) use
one continuation for both kinds of destination. Each handler proves
where its bytes live and how much work it has charged at writer entry.
[NOT](../../lean/sail/WalkExecAllNot.lean) and [SIZE](../../lean/sail/WalkExecAllSize.lean)
reuse that continuation with an eight-byte result on the caller’s stack.
The [write proof](../../lean/sail/WalkExecAllWriteValue.lean) keeps it
intact across register spills and bank length updates.
[EQUAL, BOOLAND and BOOLOR](../../lean/sail/WalkExecAllPair.lean) reuse
the writer after two source reads. One [induction over bytes](../../lean/sail/ExecPolicyPairScan.lean)
covers the four loops in BOOLAND and BOOLOR. For equal positive lengths,
EQUAL [calls `memcmp`](../../lean/sail/ExecPolicyPairEqualFinish.lean).
The proof checks both arguments and resumes for any reply satisfying
the [host contract](../../lean/sail/Link/Compare.lean).

The [byte operations](../../lean/sail/WalkExecAllByte.lean) use
a common [output prefix](../../lean/sail/ExecPolicyBytePrefix.lean).
The loop invariant only constrains a source pointer while bytes
remain. This handles zero padding after the shorter input ends and
the final decrement in BYTEREV, even if the pointer wraps. The next
load always requires a live byte.

The [numeric readers](../../lean/sail/ExecPolicyNumberFold.lean)
accumulate a big-endian value modulo 2^64. The first preserves the
reader pointer. The second reuses that register and preserves the
first number. The [second dispatch](../../lean/sail/ExecPolicyArithResult.lean)
then handles ADD, SUB, NUMEQUAL and LT. Packed MUL and MULADD enter
a [separate product handler](../../lean/sail/WalkExecAllProduct.lean)
at word 6065. Kind `0x20` is an early-success marker in packed execution.

For the product handler, a proof that a writer returns to the walker
is too restrictive. The first call returns to the handler, which then
issues another write. A [single writer step](../../lean/sail/WalkExecAllWriteState.lean)
preserves the live state after the high word. The next step observes
that state, so two writes to one register leave the low word and two
successful pushes append the high word first.

The [slice proof](../../lean/sail/WalkExecAllSliceRoutes.lean) shares
a handler across two different return addresses. The base switch
tail-calls the handler. The packed switch calls it after consuming a
kind byte. At entry the proof records how to return through that
particular caller. The [rest of the handler](../../lean/sail/WalkExecAllSlice.lean)
then needs only the raw field bytes, the decoded operands and the
next reader position. One [bit loop](../../lean/sail/ExecSliceBits.lean)
covers every alignment and width, including fields spanning two bytes.

The [base switch](../../lean/sail/WalkExecAllBaseSource.lean)
reuses source resolution for JOIN_BITS, DIGITS, REDUCE and VERIFY_EQUAL.
A descriptor
can occupy either scratch slot. The placement proof protects the
borrowed data from the entire stack frame and reader cursor. This
lets the [DIGITS loop](../../lean/sail/ExecDigitsBits.lean) write
its output in the frame and the [equality reader](../../lean/sail/ExecVerifyEqualRead.lean)
resolve a second operand without losing the first. Those two handlers
share the [receipt update](../../lean/sail/WalkExecAllBaseCharge.lean).
[JOIN_BITS](../../lean/sail/WalkExecAllJoinBits.lean) needs no
extra debit. Its two [operand calls](../../lean/sail/WalkExecAllBaseFetch.lean)
use the cursor after the scanned prefix, so the second call can
consume another selector without replaying the first.

[READ](../../lean/sail/WalkExecAllRead.lean) needs the actual witness
bytes at an arbitrary later cursor. The [boundary](../../lean/sail/WalkExecAllState.lean)
records the original bytes and their placement. Every handler already
preserves caller memory outside the bank arena. Applying that result
at the read site avoids a separate payload proof in each handler.
The allocation contract has to exclude the input stream for this to work.

For [REDUCE](../../lean/sail/WalkExecAllReduction.lean) the mode
determines the arithmetic step and which register holds the accumulator.
The [induction](../../lean/sail/ExecReductionLoopIterate.lean) is common
to all six loops. The Hamming case first takes the XOR of two bytes.
This leaves only 256 possible inputs to the [bit counter](../../lean/sail/ExecReductionHamming.lean).
Splitting that byte into two nibbles keeps kernel evaluation shallow.

Both images also check a [call through return](../../lean/sail/WalkExecSingleMain.lean)
with zero or more literal arguments. The body and main suffix can
each contain reserved pairs. The proof follows the return stack,
including the terminator read on a single-record BATCH. It covers
CLOBBER and RESTORE and compares the caller's Boolean under the
release effect laws.

The [main preflight proof](../../lean/sail/WalkPreflightMain.lean)
starts nine words before the loop. The second proposed `walk_step`
call locates a candidate in the reordered image. Both layouts check
the stack loads, initialization, call, backward branch and status
split against the linked instructions. The same [step theorem](../../lean/sail/WalkPreflightStep.lean)
covers every header and exhausted range on each iteration. A matching
program and directory in memory are premises of the proof.

Relocation hints propose callee addresses. Lean checks each target
and the instructions used in its body. The caller
supplies the ABI and mapped memory. Equivalence of
the entire programs and correctness of the symbol names remain open.

In the reordered link, **44 of 89 blocks** (5,534 words) have exactly
the same starting PC and instruction words as in the release. For these
blocks Lean checks both equalities before reusing the release proof.
The remaining 5,760 words go through the Sail decoder and encoder again.
The full link still needs a proof covering every position.

## Reproduce

Use the repository Lean toolchain, Python 3, Git, Clang 21.1.8, LLD 21
and the corresponding `llvm-objcopy`, `llvm-readelf` and `llvm-symbolizer`
on `PATH`. Run the commands in a worktree of the measured revision.
The quick check uses the local RV64 model.

```sh
git worktree add --detach .worktrees/relink 6a7337985f23d0e1b975a54a7aa93aa19fca4c2d
cd .worktrees/relink
python3 -B studies/rv64-proof-work/pipeline.py --relink
```

The [Sail check](../../lean/sail/README.md) fetches pinned sources on
first use. Give it a new output directory and keep that library for
both commands that follow. Rebuild the library after source changes.

```sh
python3 -B lean/sail/check.py --output build/sail-replay
python3 -B studies/rv64-proof-work/pipeline.py --sail-dir build/sail-replay --relink
python3 -B studies/rv64-proof-work/test_pipeline.py --sail-dir build/sail-replay
```

[Negative tests](test_pipeline.py) omit a transfer, change a target,
point at the wrong reader and redirect a branch. With the Sail library
they also change a word or a PC after selecting a proof for reuse,
then combine the release walk entry with the reordered jump table.
Each test requires rejection at the intended theorem.
