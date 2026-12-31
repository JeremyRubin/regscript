# Optional hash-backed cell runner

A host can use the optional C runner to store large register
values on another device. The verifier keeps each value’s length and
SHA-256 digest locally and checks any bytes it reads back. Choose a
workspace for each worker. A script and witness pay the same consensus
work charges with either workspace.
[Runner source](hash_cells.c) · [Runner API](hash_cells.h)

## Using the runner

Build the core archive and the optional runner object from the repository
root. Link the object before the archive when building an application.

```sh
make -C interpreter hash-cells
cc -I interpreter app.c \
    interpreter/build/hash_cells.o \
    interpreter/build/libregister_script.a -o app
```

Include `hash_cells.h` and supply an `RsCellStore` with synchronous
`put`, `get`, and `clear` callbacks. For example, a host that has
initialized `store` can reserve 35 × 32 bytes for the bank arena.

```c
RsWorkspace *workspace = rs_workspace_create_hash_cells(35, &store);
```

Check the constructor result before use. Pass the workspace to the
ordinary `rs_verify_spend` entry point, reuse it across verifications on the
worker, and release it with `rs_workspace_destroy`. The runner copies
the callback table. Keep the store context alive until the workspace is
destroyed. The reserve can range from zero to 1,000. Only named
registers use hash-backed storage. Bank entries remain resident. The
interpreter allocates the whole arena separately if it exceeds the
reserve or uses `FILL`. [Core embedding API](README.md#embedding-the-vm)

## Cell storage and integrity

Up to 32 bytes stay inline, including a full SHA256 digest. For a
33–520-byte value the trusted device keeps its exact length and SHA256
digest, and sends the value to the store under that digest. The length
determines which representation to read.

A read copies the returned bytes into a trusted buffer. Check their
length and recompute the digest before the instruction uses them. The
`RsHost.digest` callback must supply trusted SHA-256 for this check.
The store can return arbitrary data. Its callbacks must respect the C
buffer sizes and lifetimes.

The scratch holds the two largest scalar operands (2 × 520 bytes).
Base `HASH` and all `CHAIN` vectors total at most 1,024 bytes, and
`JOIN` outputs at most 520. The extended `CHAIN` can read a digit
from a 520-byte register. It releases that span before reading the
prefix. The chain state fits inline or comes from the witness.

The extended `SHA256STREAM`, including the `HASH` spelling, can read
64 full-width values. It charges
for all blocks using the trusted register lengths, then authenticates
one external register at a time. It saves the running context before
releasing each borrowed span. The destination is written only after
the entire vector has been consumed.

The interpreter reuses the scratch at the next instruction. Reads can
therefore hold multiple authenticated values at once, including when
the result overwrites a source register.

Give each active workspace its own storage namespace. An adapter may
deduplicate identical values. It must retain stored values until
`clear`, which the verifier calls once on exit if it attempted any
write. A run that produces many distinct intermediate values can
therefore store more than 15 objects off device. Storage I/O and
local integrity checks affect verification latency. The VM's hash counters
measure hashing performed by Script.

## Workspace size

| Reserve | Hash-backed workspace on arm64 |
| ---: | ---: |
| 0 | 4,656 B |
| 35 | 5,776 B |
| 1,000 | 36,656 B |

These are allocation requests at creation, before allocator overhead.
Each of the 15 named registers occupies 32 payload bytes. The runner also
reserves 1,040 bytes for authenticated operands. A full reserve supplies
32,000 bytes of bank storage, so the 520,000-byte default bank always
needs a separate allocation. [Core workspace bookkeeping](README.md#memory-bound)

## Errors and testing

`rs_verify_spend` reports `RS_HOST_ERROR` for allocation failure,
backend failure (including missing data or failed cleanup) and a
wrong nonzero length or SHA256 digest. Check `rs_workspace_error`
for the specific storage error. A failed host service also leaves
the spend unverified. Only `RS_INVALID` indicates script rejection.

The differential runner includes a file-backed adapter. This command
runs the signed fixtures and the rest of the suite with no reserved bank
space and a private temporary directory for external values.

```sh
make -C interpreter check CONFORMANCE_FLAGS='--off-device --prealloc 0'
```

Use the same flags with `check-native` to exercise native cryptography.

The [archived memory study](memory-profiles.md) compares alternative
storage designs for the retired flat leaf.

[Store API](hash_cells.h) · [File-backed adapter](conformance.py)
