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
sources and has no Lean runtime dependency. A C++ host such as Bitcoin
Core can link the generated C directly through the public header. The
source checks cover the marked C bodies. A translated implementation
or a native build for a different architecture needs its own evidence.

Before approving a leaf, a co-signer can call
`rs_scan_program(workspace, decoded)` on the exact decoded bytes.
`RS_SCAN_INVALID` means malformed framing. `RS_SCAN_SUCCESS` means
the scan reached a marker that authorizes the whole leaf, even in
unused code. Decline both results. `RS_SCAN_COMPLETE` only clears
this structural check. Review the program and its authorization
conditions separately. The scanner shares the verifier’s directory
and instruction parsing and needs no transaction services.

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
acceptance and all five result counters for successful `0xda` spends.
It exercises malformed framing, success markers in unselected arms,
aliased operands and slot reuse in a full 1,000-entry bank. Signed
fixtures include the 182-byte FIPS verifier. The runner also checks
that both C entry points reject retired control headers before invoking
the host. [Differential runner](conformance.py) · [Native port cases](conformance_cases.py)

To reproduce older flat and result-tape experiments, pin the **whole
checkout** to [`6a7337985f`](https://github.com/JeremyRubin/regscript/blob/6a7337985f23d0e1b975a54a7aa93aa19fca4c2d/interpreter/README.md).
Build and run the matching tests from that checkout. The Python demo
still uses the historical reference when a test compares leaf versions.

To exercise the supplied cryptographic backends, install OpenSSL libcrypto,
libsecp256k1 with Schnorr support, and pkg-config. Run the same suite with native cryptography.

```sh
make -C interpreter check-native
```

The local runner prints the name and reason for each skipped test.
The SLH-DSA cases require OpenSSL with SHA2-128s support. Two signing
tests also use the offline [WCT tree builder](../demo/wct_tree.c).
CI supplies both and treats any skip as a failure. To reproduce it locally,
run these commands from the repository root.

```sh
mkdir -p build
cc -O3 -std=c11 -pthread demo/wct_tree.c $(pkg-config --cflags --libs libcrypto) -o build/wct_tree
WCT_TREE="$PWD/build/wct_tree" make -C interpreter check-native CONFORMANCE_FLAGS=--require-all
```

The separate transport check compares the complete set of signed
examples, execution ticks and physical witness sizes with the
[recorded results](../demo/vectors/deque-transport.txt) using Zstd 1.5.7.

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

A host that keeps large register values off device can link the optional
`hash_cells.o` runner alongside the core archive.
[Hash-backed cell runner](hash-cells.md)

## Embedding the VM

Create one workspace per worker and reuse it across inputs.
`rs_workspace_create_memory(1000)` reserves 520,000 bytes for the bank arena.
Check the result for allocation failure and call
`rs_workspace_destroy(workspace)` when the worker stops. The VM
initializes its state on every call, including after a failed spend.

The host parses the transaction’s canonical encoding and selects the
leaf version. Pass the parsed witness in wire order, including an empty
stream if present, then the program, control block, and optional annex.
The VM checks the witness structure and size, control header, path length,
and annex marker before asking the host to verify the commitment. The
only accepted control header is provisionally `db` (leaf `0xda`).
A one-byte control block means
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
   from the witness first. Reject a raw miss for Tapscript (`0xc0`).
   For other leaf versions, including unassigned ones, on a miss the host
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
supply that span directly. For larger compressed items, the host must
also enforce the [execution read rules](../register-script.md#execution-page-reads).
A successful `z16_decode_p2` checks the decoder's match reads. Even
with the entire decoded program in memory, a routine can later read
a page that the schedule has already evicted. The pooled C call alone
cannot detect that violation.

Budget for the encoded input, a separate `Z16Workspace` and the output.
For P2 the decoder needs 64 contiguous 2 KiB slots in addition to the
VM arena and any resident copy. Copy page data needed beyond the
callback and discard tentative results on failure. The encoder's
`z16_plan` also needs a distinct, aligned `uint16_t` array with
`ceil(D / 2048)` entries for decoded length `D`.
[Decoder memory bounds](../p2mr-program-compression.md#fixed-memory-decoding)

The [resource limits](../p2mr-program-compression.md#resource-limits)
apply during validation. A relay may additionally require compression
to save bytes. Recompute the physical size and default contribution
for the selected presentation before checking the transaction budget.
[Wire format](../p2mr-program-compression.md) · [Decoder API](../p2mr-program-compression/z16.h) ·
[Reference page checks](../demo/register_validation.py)

A false return zeros the transaction balance. Before reporting an
invalid spend, check `rs_workspace_error` and the host's own diagnostics.
An allocation, storage or host failure leaves the spend unverified.
Successful inputs share the available ticks in any order.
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
instruction fails if it needs a callback the host omitted. The
`digest` callback writes the 32-byte SHA256 of the concatenated spans. An omitted
`chain` callback selects the digest-based fallback. When Schnorr
verification runs successfully and finds an invalid signature, the
callback returns success with `*valid = false`. The program can inspect
that value. An unsuccessful callback ends execution immediately. The
API reports whether the spend passed. If the host needs to distinguish
an outage from a rejected spend, it records its operational error separately.

The [legacy hash proposal](../register-script-legacy-hashes.md) assigns
RIPEMD160 and SHA1 to markers in `0xda` by a later soft fork. It composes
HASH160 from SHA256 and RIPEMD160. In this release the proposed
headers are SUCCESS markers. The scanner stops before execution
and never passes them to a host callback.

The optional hash backend processes segments directly and snapshots a
SHA256 context after the common chain prefix. The curve backend uses
libsecp256k1 for ID 0 and OpenSSL for named P-521. Explicit-domain validation
and signature verification use fixed-capacity arithmetic for widths 1–66,
with stack scratch and a portable SHA-256 challenge. A host verifying many
signatures on the same curve can reuse an `RsNativeCurve` on a worker.
Explicit descriptors retain the explicit-domain rules and tariff even if
their bytes match a registered curve.
[Hash callbacks](openssl_hash.h) · [Curve callbacks and prepared domains](native_curve.h)

A Bitcoin Core integration would need a separate, audited P-521
backend. The OpenSSL measurements illustrate attainable throughput.
Benchmark the chosen backend across target CPUs before fixing the
named tariff. The generic explicit-curve path has different costs and
cannot justify that price. The verifier’s source checks do not prove
the arithmetic of a replacement library.

## Memory bound

A RegScript program may use at most **520,000 bytes** for its
memory slots. A fixed-width slot costs its width. A variable-width slot
costs two bytes plus its maximum width. Region descriptors, cursor state,
routine spans, the register workspace and bounded control frames are
additional.

Each of the 255 possible cursors has a fixed region binding and a
four-byte age. The workspace reserves 1,020 bytes for these ages.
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

The default bank has 1,000 slots of 520 bytes each. It keeps lengths in
the workspace, separate from the arena. Programs that declare their own
regions instead place each variable-width slot’s length in the arena.

`rs_workspace_create_memory(prealloc)` reserves all 15 registers and
`prealloc × 520` bytes of arena space, with `prealloc` in 0 through 1,000.
A smaller reserve affects allocation only. It leaves the program’s slot
limits and work charges unchanged.

| Reserve | In-memory workspace |
| ---: | ---: |
| 0 | 10,880 B |
| 35 | 29,080 B |
| 1,000 | 530,880 B |

These are allocation requests at creation on arm64, before allocator
overhead. The 3,080-byte header includes 255 cursor ages and 1,015
lengths. Temporary arenas cost up to another 520,000 bytes during execution.
[Workspace allocation](workspace.c) · [Cell access](memory.c) ·
[Hash-backed workspace sizes](hash-cells.md#workspace-size)

### Control flow and input

The [resident reader](internal.h) borrows the decoded program for the
whole verification. The checked operations [`rs_byte` and `rs_take`](memory.c)
advance only on success. Dispatch uses `rs_peek` or `rs_next` after a
bounds check. A `PROGRAM` slice borrows an absolute range after checking
its length. `rs_reader_at` locates bytes in the current routine, including
the curve descriptor that stays borrowed after the instruction returns.

`rs_program_position` converts a routine offset to an absolute byte
offset for `SIGHASH` and call frames. `rs_resume` restores the caller's
base, limit and position from its saved offsets. These
[generated helpers](../lean/RegScript/Verifier/Programs/Reader.lean)
are statically inlined in the release RV64 image. They do not check a
P2 tape. A streaming reader would also need to keep borrowed values
valid across page replacement.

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
