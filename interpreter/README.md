# Register Script in C11

To verify a P2MR input, pass its witness and an `RsHost` that supplies
transaction and cryptographic services. The interpreter checks the
commitment, scans and runs the program under its own allowance, and
returns a status and work counts. The core builds with the C standard
library and accepts control paths at depths 0 through 128.
[Public API](register_script.h) · [Register Script BIP](../register-script.md)

The interpreter translation units and their local includes use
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

For relay policy, check the same decoded span after `rs_verify_spend`
returns `RS_VALID`. A caller that discourages structural SUCCESS can
use `rs_scan_program(workspace, decoded) == RS_SCAN_SUCCESS` to identify
that case. Keep the policy decision separate from consensus acceptance.
Authentication and funding still apply to every marker. A valid empty
`MAIN` and early SUCCESS both have zero dispatches, so the counters alone
cannot identify the exit. The [benchmark](benchmark.c) checks this
distinction before timing. Its `normal` and `success` fixture labels
require `RS_SCAN_COMPLETE` and `RS_SCAN_SUCCESS`, respectively.

`SPECSTR` IDs 0–6 load precomputed 32-byte constants. The
[table proof](../lean/RegScript/CSource/Value/ConstantTags.lean)
checks the C initializer against six SHA256 tag digests and the literal
SLH-DSA prefix. IDs 16–22 load [40-byte SHA-256 starting states](../register-script-introspection.md#initial-and-tagged-states).
An unassigned ID ends the structural scan with SUCCESS.

## Transaction fields and hashing

The `RsHost.transaction` callback returns a borrowed `RsSpan` valid until
the next callback. Supply fields from the same transaction, spent
outputs and input selection used for signature checks. Keep the data
independent of the verifier workspace.

* Use the [wire field codes](../register-script-introspection.md#indexed-transaction-fields)
  for `TXGET`. The verifier passes zero as the index for direct fields.
  The dispatch tick covers any field up to 520 bytes. Resolve indexed
  fields directly from the parsed transaction and spent outputs.
* Return the host's validated transaction totals in constant time.
  `RS_TX_SPENDING_TOTAL` (`0x0d`) sums all spent output values, including
  inputs outside RegScript. `RS_TX_FEE` (`0x0e`) subtracts every new
  output value from that sum. Each result is eight little-endian bytes
  in satoshis. Reuse the same cache for every input. A scan on each
  callback could make repeated reads quadratic.
* For `RS_TX_INPUT_PATH` (`0x100`), return authenticated sibling bytes in
  leaf-to-root order, with no control byte or internal key. A valid
  empty path returns `RS_VALID` and length zero. Keep the callback's
  `unsigned field` intact. Narrowing it to a byte would turn a
  `LOADPATH` request into `RS_TX_VERSION`.
* Return `RS_INVALID` for a missing index or ineligible path.
  Report unavailable data, inconsistent totals or service failures
  as `RS_HOST_ERROR`. Never wrap a sum or a negative fee.
  The wrapper also reports malformed fixed widths, annex flags and
  path lengths as host errors. A valid script over 520 bytes fails
  the script read without invalidating other fields.

Rebuild the host with the [current header](register_script.h). Earlier
hosts used `0x0d` for sibling paths and earlier scanners accepted
`0x0d` and `0x0e` as structural `SUCCESS` markers.

On resident storage, finalization from the literal IV uses the host
digest callback. A framed vector can pass up to 128 spans to the callback,
one length and value per segment. Saved contexts, external-cell streams
and `PATH TAPBRANCH` use the portable SHA-256 implementation. The [benchmarks](../studies/pricing/extensions.md)
compare it with whole-message hashing. The [conformance suite](extension_conformance.py)
exercises the resident and external-storage backends against Python.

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
fixtures include the 167-byte FIPS verifier. The runner also checks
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

For pricing measurements against Bitcoin Core, add a C++20 compiler and
run the [Core SHA-256 benchmark](../studies/pricing/README.md#bitcoin-core-sha-256).
The optional target uses the [pinned sources](vendor/bitcoin-core/README.md)
and the same C interpreter as the OpenSSL benchmark. The library,
conformance runner and WebAssembly build keep their existing dependencies.

```sh
make -C interpreter bench-core
interpreter/build/regscript_bench_core --sha256
make -C interpreter check-bench-core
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
static RsStatus app_domain(void *user, RsSpan descriptor)
{
    return rs_native_domain(user, descriptor) ? RS_VALID : RS_INVALID;
}

RsHost verifier = {
    .user = &input,
    .version = input.tx_version,
    .lock_time = input.tx_lock_time,
    .sequence = input.sequence,
    .authenticate = app_authenticate_p2mr,
    .sighash = app_tapsighash,
    .transaction = app_transaction_field,
    .digest = rs_openssl_digest,
    .chain = rs_openssl_chain,
    .domain = app_domain,
    .schnorr = rs_native_schnorr,
};
RsResult counters;
RsStatus status = rs_verify_spend(workspace, &verifier, witness, item_count,
                                  NULL, &counters);
```

Compare `status` explicitly. Only `RS_VALID` accepts the spend. Only
`RS_INVALID` establishes a consensus failure. `RS_HOST_ERROR` leaves the
spend unverified, including when a callback fails, a required service
is absent, or the workspace cannot complete cleanup. Propagate that
failure to the node's operational error handler. The optional counters
are cleared on both failure paths. `rs_workspace_error` gives additional
detail for storage, integrity and allocation failures.

1. Compute the physical block weight, including all witnesses. Retain
   the ordinary signature-operation checks.
2. Check each program commitment against the bytes on the wire first.
   Reject a raw miss for Tapscript (`0xc0`). For other versions a miss
   permits a tagged `0x04` compact Zstd item. Read `z16_size` after the
   selector and enforce the 16× expansion bound against the serialized
   witness before allocating output. Authenticate the decoded bytes.
3. For every authenticated `0xda` input call
   `rs_input_cost(witness_bytes, decoded_program, &cost)`. Include all
   CompactSize prefixes, control and annex in the witness size. Add
   `cost.extra_weight` to the running weight using checked arithmetic.
   Reject a total over 4,000,000 WU before running scripts. Other inputs
   supply no ticks. The [Python host](../demo/register_validation.py)
   equivalently charges each participating input's base and excess
   together after accounting for everything else.
4. Call `rs_verify_spend` for each such input. Supply the original wire
   witness. For compact inputs replace the example's `NULL` with a
   pointer to the authenticated decoded span. The verifier derives a
   private meter from the same header and physical length. Unused ticks
   expire when that input returns.

Through 128 KiB, `z16_decode` can supply the program span directly. For
larger compact items, use `z16_decode_p2` to check match reads and retain
the decoded program. The verifier checks [execution reads](../register-script.md#execution-page-reads)
against the schedule in the original item, including calls back into
earlier pages. Having resident bytes does not permit a read after eviction.

Budget for the encoded input, a separate `Z16Workspace` and the output.
For P2 the decoder needs 64 contiguous 2 KiB slots in addition to the
VM arena and any resident copy. Copy page data needed beyond the
callback and discard tentative results on failure. The encoder's
`z16_plan` also needs a distinct, aligned `uint16_t` array with
`ceil(D / 2048)` entries for decoded length `D`.
[Decoder memory bounds](../p2mr-program-compression.md#fixed-memory-decoding)

The [resource limits](../p2mr-program-compression.md#resource-limits)
apply during validation. A relay may additionally require compression
to save bytes. Recompute the physical size and default allowance
for the selected presentation and recheck effective weight.
[Wire format](../p2mr-program-compression.md) · [Decoder API](../p2mr-program-compression/z16.h) ·
[Reference page checks](../demo/register_validation.py)

[Compute limits and charges](../register-script.md#work-accounting)

The three transaction callbacks have distinct responsibilities.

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
- `transaction` supplies [indexed fields and authenticated paths](#transaction-fields-and-hashing).
  The VM requires it when executing `TXGET` or `LOADPATH`. Omitting it
  then produces `RS_HOST_ERROR`.

The verifier requires `authenticate`, `sighash`, `digest`, `domain`
and `schnorr` even for programs that reach SUCCESS. `authenticate`,
`sighash` and `domain` report `RS_INVALID` for a completed negative check and
`RS_HOST_ERROR` for an operational failure. The example's domain
predicate is deterministic and uses fixed-capacity storage.

`digest` writes the 32-byte SHA256 of the concatenated spans. Omitting
`chain` selects the digest-based fallback. A false return from `digest`,
`chain` or `schnorr` always signals host failure. A completed Schnorr
check returns true and writes either mathematical verdict to `*valid`.
The instruction compares that verdict with its required expectation.
An outage cannot satisfy a negative check.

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
