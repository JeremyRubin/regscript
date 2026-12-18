# Reviewing the release proofs

**What would change in the Lean program if this C expression changed?**
Start with that question when reviewing a source update. The Lean kernel
checks theorems about Lean terms. During elaboration,
[`clangDefinition`](RegScript/CSourceFrontend.lean) asks Clang to print a
preprocessed declaration, including its body, and returns a string.
Each caller decides how much of that string determines the Lean term.
The link to the files on disk relies on Clang, the selected translation
unit, the build dependencies and the importer. There is no general
interpreter for C in these proofs.

## Two examples you can check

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

Both proofs use [the same comparison operators](RegScript/CSourceComparison.lean).
The importer takes decimal operands and comparisons from Clang. The
kernel checks that rendering those fields in the supported grammar
reconstructs the complete printed function. The Lean code runs with
those same fields. Updating a numeric bound in C therefore changes
the program being proved. The fixed control flow, the mapping between
`Comparison.symbol` and `Comparison.test`, and the interpretation of
C types and memory still need review.

| C function | What the proof checks | Remaining interpretation |
| --- | --- | --- |
| [`page_slot`](RegScript/ZstdNativeOutput.lean) | `SlotLookup` carries both comparisons, the field width, divisor, masks and load threshold. `slotAt_eq` proves the resulting slot equals the wire choice. `slot_load_bounds` checks the shift, bit index and the actual one- or two-byte load for a page present in an admitted item. | Inspect the pointer calculation, branch order, casts and [`le16`](RegScript/ZstdPrimitives.lean). The value theorem alone cannot rule out an extra masked byte load. |
| [`rs_uleb32`](RegScript/Header.lean) | `UlebLoop` carries the initial state, shift bounds and step, high-byte checks, payload mask and termination test. `early_width` and `read_u32_eq` compare `nativeU32` with an independent base-128 parser on every byte string, including the unread suffix. | Inspect `rs_byte`, the loop and store order, the zero high digit check, and the use of natural arithmetic for in-range values. Callers discard the partially consumed cursor on failure. The enclosing `read_deque_header` still uses a checked template and handwritten branches. |

Run the [source change tests](check_source_changes.py) from `lean/` after
`lake build` with `python3 -B check_source_changes.py`. They change C
in temporary copies. Supported edits must reach the named semantic
proof. An extra return must fail during import. These checks exercise
the connection to source. The universal claims come from the theorems.

## Resident verifier

[`pooled_eq` and `standalone_eq`](RegScript/CSourceReleaseVerifier.lean)
compare the physical machine model with the executable interpreter for
the `0xda` leaf. They cover acceptance and receipts under the resident
workspace contract. [`pooled_receipt`](RegScript/CSourceReleaseAccounting.lean)
also proves that ticks spent plus ticks remaining equal the starting
balance on success. The table identifies where to review the
major steps of the [release build](RegScript/Release.lean). A single
result can depend on several kinds of source check.

| Code to inspect | What determines the model | What to review |
| --- | --- | --- |
| [Workspace](RegScript/CSourceDeclaredWorkspace.lean) and [directory](RegScript/CSourceReleaseDirectory.lean) | `checkWrapper` checks the spelling of `run_deque_program` and imports register and routine counts. Layout and definition templates bind selected sizes. Directory integer reads use `nativeU32`. | Inspect storage selection, allocation, layout arithmetic and which errors are observable. The caller supplies an available workspace with 520-byte cells. |
| [Control flow](RegScript/CSourceDriver.lean) and [signature sites](RegScript/CSourcePhysicalSite.lean) | `decode` recognizes the walk loop, its continuation test and its return expression. `Runs` models each iteration. Physical site lookup uses a separate [layout walk](RegScript/CSourceReleaseLayoutDriver.lean). | Inspect the supplied step function, scratch storage and the interpretation of the status values and loop ordinals. |
| [Batch calls](RegScript/CSourceReleaseBatch.lean) | `cBatchReplay!` checks the definitions of three C functions and selects `scannedReplay`. | The order of reads, cursor initialization, calls, charges and errors is modeled by hand. |
| [Policy dispatch](RegScript/CSourcePolicyExecRoute.lean) | The switch representation supplies the rendered cases and the route. Label values come from C enums. | Check the handler behind each arm. Proving the route alone leaves the handler's effects open. |
| [Arithmetic](RegScript/CSourceReleaseArithmetic.lean) | `actionTable` reads case labels, enum values and recognized return expressions from [policy.c](../interpreter/policy.c). `run_eq` checks the resulting dispatch for all 256 bytes. | Each recognized expression has a handwritten meaning in `run`. Check operand order, widths and the order of writes. |
| [Hash charges](RegScript/CSourceCompute.lean) | `hashReturn!` translates the return expressions from [hash.c](../interpreter/hash.c) into Lean arithmetic. `chain_eq` and `path_eq` compare the formulas to the tariff. | Lean uses natural numbers. Check the translation, C intermediate widths and the bounds supplied by callers. |
| [Entry debit](RegScript/PooledEntry.lean) | `debitProgram` contains one list of statements. Lean checks that its rendering matches C and executes that list with `runDebit`. | Compare each `DebitStmt.render` case with its interpreter case, including early returns. |
| [Transaction reservation](RegScript/Admission.lean) | `cReserve!` checks the complete driver against `reserveBody`, then emits a handwritten Lean function. The limits come from C enums. | Compare the function separately with [verify.c](../interpreter/verify.c). Updating the expected text alone can leave the accumulator or rejection rules stale. |

## Host and Nano

[`BaseMode.verifyZstd_eq`](RegScript/BaseModeProof.lean) combines the
resident decoder and verifier proofs. Both sides use the same
[transaction wrapper](RegScript/ReleasePresented.lean).
[`resolve_committed`](RegScript/ReleaseHost.lean) proves that a successful
raw or decoded candidate satisfies the supplied commitment predicate.
Review the predicate, the [signature context](RegScript/ReleaseSpend.lean),
the spent outputs, the original transmitted length and the initial tick
balance. A shared mistake in these inputs can leave the equality true.
The application must supply matching hash, signature and curve services,
including any accelerated `CHAIN` implementation.

[`NanoBase.verifyWith_eq`](RegScript/NanoVerifier.lean) compares two Lean
implementations with a common resident decoder. `BaseMode.verifyNano_eq`
adds the C model and its assumptions. The separate
[`RawSpend.program_eq`](RegScript/NanoProgramReceipt.lean) proves the
receipt of a [Lean bit program](RegScript/NanoBase.lean) against
[`BaseMode.verify`](RegScript/BaseMode.lean), which uses historical 4HALF.
The [CLI](RegScript/Resident.lean) uses compact Zstd for integrated Nano
and restricts the closed program to raw presentations.

## Compact Zstd

The [importer](RegScript/ZstdSource.lean) reads [z16.c](../p2mr-program-compression/z16.c)
in C11 mode with libc fortification disabled. The active Clang branch
uses a builtin for `floor_log2`. Its portable fallback needs separate review.
[Layout limits](RegScript/ZstdLayout.lean) come from enums.
[`seqArray!`](RegScript/ZstdSequences.lean) reads array initializers and
checks their values against Lean tables.

[`Native.decode_eq`](RegScript/ZstdNativeDecode.lean) compares the native
model with the wire model on failure, output and sequence trace. All
31 C function bodies have declaration checks. Apart from the fields
called out here, their operations are handwritten. Use this map to
review changes to [the decoder](../p2mr-program-compression/z16.c).

| C functions | Lean model and review focus |
| --- | --- |
| `page_slot`, `destination`, `advance`, `emit_literals`, `emit_paged_match` | [Output](RegScript/ZstdNativeOutput.lean) derives the slot fields described above. Inspect owner installation before reads, fragmentation and callback timing. |
| `copy_match`, `copy_ends` | [Copying](RegScript/ZstdCopy.lean) uses the same thresholds in the C rendering and width choice. Inspect the fixed loop, addresses and `memcpy` preconditions. |
| `take`, `le16`, `le32`, `floor_log2`, `start_bits`, `smaller` | [Primitives](RegScript/ZstdPrimitives.lean) model backed spans, byte order, bit positions and integer widths. |
| `read_prefix`, `z16_size` | [Admission](RegScript/ZstdPrefix.lean) separates prefix acceptance from payload checks. The caller applies the expansion limit. |
| `read_field`, `build_fse`, `read_fse` | [Header reader](RegScript/ZstdHeader.lean) and [FSE tables](RegScript/ZstdNativeFse.lean) model buffered reads, normalized counts and placement. Check signed fields and shifts. |
| `read_weights`, `read_huffman`, `read_literals`, `copy_literals` | [Entropy tables](RegScript/ZstdNativeEntropy.lean) and [literals](RegScript/ZstdLiterals.lean) cover weights, table writes, split requests and stream ends. The block model combines literal requests into one. |
| `look`, `field`, `resolve_offset`, `sequence_table`, `compressed_block` | [Sequences](RegScript/ZstdSequences.lean) and the [native loop](RegScript/ZstdNativeSequences.lean) cover word reads, recent distances, table reuse and immediate copies. Check state updates on errors. |
| `decode`, `z16_decode`, `z16_decode_p2`, `z16_plan` | The [block loop](RegScript/ZstdNativeDecode.lean) tracks produced bytes and final-block checks. The [entry models](RegScript/ZstdABI.lean) interpret caller capacities, null buffers and visible results. |

The [entry proofs](RegScript/ZstdABI.lean) include [P2 page replay](RegScript/ZstdPhysical.lean)
and [match lifetimes](RegScript/ZstdPlan.lean). Review callback ordering
and page reuse. The visitor must read each page before reuse and the
caller must discard provisional output on failure. Scheduled VM reads
are a separate obligation. The [resident decoder](RegScript/ZstdHost.lean)
rejects scheduled candidates.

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

1. Follow the imported value to the definition used in the theorem.
   For a declaration check, review both the changed source and the Lean
   operation. Check whether the two sides share the affected definition.
2. Inspect the build flags and active branches. Applying these results
   to a binary assumes backed, separate buffers, [available storage](RegScript/CSourceDeclaredWorkspace.lean),
   correct host services, ABI, compiler and libraries. The transaction
   comparison assumes successful cleanup. Check C aliasing, shifts and
   overflow separately.
3. Rebuild the [release](RegScript/Release.lean) and [recheck the proofs](README.md#coverage-of-the-current-release).
   Add a case that distinguishes old and new behavior to the applicable
   [verifier](check_spends.py), [Zstd](check_zstd.py) or
   [4HALF](check_four_h.py) comparison. A fresh kernel check alone
   does not rerun Clang.
