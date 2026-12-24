# Register Script in C11

To verify a P2MR input, pass its witness and an `RsVerifier` that supplies
transaction and cryptographic services. The interpreter checks the
commitment, scans and runs the program, and returns the result and work
counts. For inputs that share a budget, reserve the transaction’s work
before calling the pooled verifier. The core builds with the C standard
library and accepts control paths at depths 0 through 128.
[Public API](register_script.h) · [Register Script BIP](../register-script.md)

The six core translation units and their local includes use
[functions generated from Lean](../lean/README.md#generating-the-verifier-and-compact-decoder).
Edit the corresponding programs before changing a marked region.
The [proof review guide](../lean/PROOF_TRUST.md#resident-verifier)
maps each file to its checks. The ordinary C build uses the committed
sources and has no Lean runtime dependency.

The [SPECSTR lookup](../register-script.md#instructions) copies a
precomputed 32-byte value. The [table proof](../lean/RegScript/CSource/Value/ConstantTags.lean)
checks the C initializer against six SHA256 tag digests and the literal
SLH-DSA prefix. The first unassigned ID, 7, ends the structural scan
with SUCCESS.

## Building and testing

Build the library and run the conformance suite from the repository root.
The tests use Python 3.14 with `compression.zstd` to encode signed fixtures.

```sh
make -C interpreter
make -C interpreter check
```

The first command builds the in-memory library `build/libregister_script.a`.
The second compares the C interpreter with the Python reference on
acceptance and all five result counters for successful spends, including
the signed 182-byte FIPS verifier and earlier flat vector. It also checks malformed framing,
success markers in unselected arms, aliased operands and stack-slot reuse
at the 1,000-value limit. The C verifier also replays the earlier flat and result-tape profiles. [Differential runner](conformance.py) · [Native port cases](conformance_cases.py)

To exercise the supplied cryptographic backends, install OpenSSL libcrypto,
libsecp256k1 with Schnorr support, and pkg-config. Run the same suite with native cryptography.

```sh
make -C interpreter check-native
```

The native backend compiles its checked-in curve kernels as ordinary C11.
They cover small explicit-domain validation, fixed-width P-521 checks,
and the digit operations for Montgomery multiplication and subtraction.
Maintainers use the pinned Lean toolchain to regenerate the C after
changing a kernel.
[Public header](curve_kernels.h) · [Generated C](generated/curve_kernels.c) · [Generated limb operations](generated/curve_limb.h)

From the repository root, regenerate, verify the checked-in file, or run
the C-only differential tests with the native cryptographic libraries.

```sh
python3 lean/generate_curve_kernels.py
python3 lean/generate_curve_kernels.py --check
make -C interpreter check-curve-kernels
```

A host that keeps cell payloads off device can link the optional
`hash_cells.o` runner alongside the core archive.
[Hash-backed cell runner](hash-cells.md)

## Embedding the VM

Create one workspace per worker and reuse it across inputs.
`rs_workspace_create_memory(1000)` reserves the full in-memory stack.
Check the result for allocation failure and call
`rs_workspace_destroy(workspace)` when the worker stops. The VM
initializes its state on every call, including after a failed spend.

The host parses the transaction’s canonical encoding and selects the
leaf version. Pass the parsed witness in wire order, including an empty
stream if present, then the program, control block, and optional annex.
The VM checks the witness structure and size, control header, path length,
and annex marker before asking the host to verify the commitment. The
current control header is provisionally `db`. Historical flat and
result-tape examples use `e9` and `f7`. A one-byte control block means
the TapLeaf hash must match the output root directly.
[Depth-zero P2MR rule](https://github.com/bitcoin/bips/pull/2388)

For example, a host using the bundled crypto providers can initialize its
per-input verifier as follows. The `app_` functions and `input` object
belong to the host.

```c
RsVerifier verifier = {
    .user = &input,
    .version = input.tx_version,
    .lock_time = input.tx_lock_time,
    .sequence = input.sequence,
    .authenticate = app_authenticate_p2mr,
    .sighash = app_tapsighash,
    .digest = rs_openssl_digest,
    .chain = rs_openssl_chain,
    .domain = rs_native_domain,
    .schnorr = rs_native_schnorr,
};
RsResult counters;
bool valid = rs_verify(workspace, &verifier, witness, item_count, &counters);
RsWorkspaceError storage_error = rs_workspace_error(workspace);
```

`rs_verify` runs a raw single-input transaction with its declared or
default budget. Use the pooled API to validate a block.

1. Start the block with `RS_BLOCK_COMPUTE_LIMIT` (4,000,000 CU).
2. For each transaction, check the program commitments. Try the bytes
   from the witness first. If the raw commitment check fails, the host
   can decode a tagged `0x04` item with compact Zstd and check the decoded
   bytes. Call `z16_size` on the body after the selector and enforce the
   16× expansion bound against the serialized input witness before
   providing output storage.
3. Call `rs_reserve_transaction` once with the serialized witness size
   of each input. Supply the decoded program for each `0xda` input and a
   null program for the others. The other inputs contribute the default
   if the transaction contains any `0xda` input. If reservation fails,
   both output balances retain their original values.
4. A successful reservation deducts CU from the block and returns a
   transaction balance in ticks, at four ticks per CU. Pass that balance
   by address to `rs_verify_pooled` for each participating input. The
   callback sees the authenticated decoded program. Pass the transmitted
   item’s payload length separately, excluding its CompactSize prefix.

The C VM takes a resident program. Through 128 KiB, `z16_decode` can
supply that span directly. Larger compressed programs also require
checking every VM page read against the schedule. `z16_decode_p2`
checks compression matches alone. A successful pooled result on a
materialized buffer is insufficient for a scheduled spend.
[Wire format](../p2mr-program-compression.md) · [Decoder API](../p2mr-program-compression/z16.h) ·
[Reference page checks](../demo/register_validation.py)

A failed input zeros the transaction balance and invalidates the
transaction. Successful inputs share the available ticks in any order.
Unused ticks expire with the transaction. [Compute limits and charges](../register-script.md#work-accounting)

The two transaction callbacks have distinct responsibilities.

- `authenticate` verifies the exact selected program and control path against
  this input's spent P2MR output. It binds the verified TapLeaf hash and the
  actual annex to the context subsequently used by `sighash`. A success marker
  can authorize the leaf only after this callback succeeds.
- `sighash` computes TapSighash for the supplied flag and selected site
  using the host's transaction and spent-output aggregates. The site is
  `0xffffffff` or, with `CODEPOSITION`, the byte offset of the instruction
  header in the entire decoded program. The VM calls the host once on
  first use of a hash type and reuses that digest until the position
  changes. Changing position invalidates all seven hash-type slots.
  The host also supplies the unsigned transaction
  version, lock time and current input sequence for the four timelock modes.

Set the remaining callbacks to the host’s cryptographic operations. An
instruction fails if it needs a callback the host omitted. An omitted
`chain` callback selects the digest-based fallback. When Schnorr
verification runs successfully and finds an invalid signature, the
callback returns success with `*valid = false`. The program can inspect
that value. An unsuccessful callback ends execution immediately. The
API reports whether the spend passed. If the host needs to distinguish
an outage from a rejected spend, it records its operational error separately.

The optional hash backend processes segments directly and snapshots a
SHA256 context after the common chain prefix. The curve backend uses
libsecp256k1 for ID 0 and OpenSSL for named P-521. Explicit-domain validation
and signature verification use fixed-capacity arithmetic for widths 1–66,
with stack scratch and a portable SHA-256 challenge. A host verifying many
signatures on the same curve can reuse an `RsNativeCurve` on a worker.
Explicit descriptors retain the explicit-domain rules and tariff even if
their bytes match a registered curve.
[Hash callbacks](openssl_hash.h) · [Curve callbacks and prepared domains](native_curve.h)

## Memory bound

A RegScript program may use at most **520,000 bytes** for its
memory slots. A fixed-width slot costs its width. A variable-width slot
costs two bytes plus its maximum width. Region descriptors, cursor state,
routine spans, the register workspace and bounded control frames are
additional.

Each of the 255 possible cursors has a fixed region binding and a
four-byte age. Their ages reuse up to 1,020 bytes of the workspace's
2,000-byte stack order array, which declared layouts leave unused.
Before execution, the interpreter clears the declared ages to zero
even on a reused workspace. Initialization costs no ticks. Ages persist
across calls and returns.

Programs containing only `EMPTY` declarations reuse the
resident reserve when it covers the declared bytes. With a smaller
reserve, the interpreter obtains the memory allocation after the scan and
releases it at input exit. When a program uses `FILL`, it obtains
a fresh zero-backed allocation for the whole memory arena. Even a reused
workspace therefore exposes only the specified initial values. Fixed
slots contain zero bytes at their declared width. A variable slot's
zero length word denotes the empty value. The ring's count and first
index stay in the descriptor. Both endpoints and indexed reads and
writes access a constant number of slots.

**TODO — measure memory alignment.** Compare the packed arena with
eight-byte-aligned memory region starts on the same arithmetic-heavy spends.
Measure the layout change with the same integer loads first, then test
whether a native word-load path improves it. Record validation time
and check that both layouts return the same receipts.

Eight-byte alignment needs at most seven padding bytes per memory region start.
A host arena for 64 memory regions
could reserve 520,448 bytes to fit the full 520,000-byte limit plus
padding. The extra 448 bytes are about 0.09% of a full-size arena.
Compare keeping that allowance in each full-size reusable workspace
with computing the actual padding for each allocation, especially
small allocations for `FILL`. The allowance covers memory region starts.
Aligning each cell in a memory region with a different stride needs its own
layout and size calculation.

For the archived flat profile, `rs_workspace_create_memory(prealloc)` reserves all 15 registers and
`prealloc` of the 1,000 cells shared by the main and alternate stacks.
The reserve accepts 0 through 1,000. During a verification, pushes reuse
freed cells first. A new peak above the reserve allocates a payload whose
address stays stable until verification returns. The interpreter frees
those payloads and their pointer index after success or failure. At a
reserve of 1,000, ordinary bytecode execution needs no further allocation. At
zero, a program that uses only registers needs no stack-cell allocation.

Historical `f6` routine leaves allocate an additional result tape bounded by the smaller
of 4,000,000 bytes and 16 times the serialized witness length. Every
returned value occupies its payload size plus four bytes until the
schedule discards the loop iteration or execution ends. The schedule
also uses fixed-size native stack arrays for up to 255 definitions
and 3,825 four-byte argument-distance predictors. Calling a body uses
one ordinary walker, with its original loop and branch bounds.

The interpreter addresses named registers and reserved stack cells
directly. Payload storage determines the size of each workspace.
[Hash-backed workspace sizes](hash-cells.md#workspace-size) · [Alternative memory profiles](memory-profiles.md)

| Stack reserve | In-memory workspace |
| ---: | ---: |
| 0 | 11,880 B |
| 35 | 30,080 B |
| 1,000 | 531,880 B |

These are allocation requests at creation on arm64, before allocator
overhead. The 4,080-byte header includes 1,000 stack order indices
and 1,015 lengths. Each additional stack cell costs one 520-byte payload
allocation. The spill index grows geometrically up to one pointer per
unreserved cell (8 bytes each on this build). Growing the index can
temporarily require both its old and new allocations.

Each live stack value owns one cell. Releasing a cell links its index into
the free list using its 16-bit length entry, leaving payload bytes intact
for the current instruction. A push can always reuse a freed cell,
regardless of the previous value's length. The two stacks occupy opposite
ends of the same order array. Moving a deep value shifts indices.
[Workspace allocation](workspace.c) · [Cell access](memory.c)

### Control flow and input

Each pass uses one program cursor. Entering an `IF` or `REPEAT` saves the
enclosing body's end and the offset at which to resume. Both offsets fit
in 32 bits under the 4,000,000-byte witness limit. With at most 32
conditionals and four loops, the walker reserves 36 frames (432 bytes on
arm64). All active routines share those frames. A batch preserves the
active loop ordinal and resumes at its next record after each return.

Nested calls must target an earlier stored body. The execution loop
can therefore keep all return positions in 255 fixed frames (4,080
bytes on arm64), with constant native call depth. Aliases share the
body and its nesting limits. Each ID keeps its own arity and result mask.

Only main can request `RESTORE`. One scratch register file uses 7,830
bytes for fifteen 520-byte values and their lengths. Result registers
write through to the caller. Other registers read the caller's value
until their first write, including argument assignment. Nested calls see
the same working values. Returning to main clears two masks and leaves
the scratch bytes inaccessible until overwritten.

The program, stream, control block and annex are borrowed in both
workspace modes. The workspace sizes above exclude native stack frames,
the caller's input storage, and crypto or storage backend internals.
[Control walker](verify.c)
