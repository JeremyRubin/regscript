# Optional hash-backed cell runner

A host with a small trusted memory budget can keep large register and
stack values off device. The ordinary C interpreter keeps these values
in memory. An application that links the optional runner chooses a
workspace for each worker. The same Script and witness run in either
workspace and pay the same consensus work charges.
[Runner source](hash_cells.c) · [Runner API](hash_cells.h)

## Using the runner

Build the core archive and the optional runner object from the repository
root. Link the object before the archive when building an application.

```sh
make -C bip-pq-suite/interpreter hash-cells
cc -I bip-pq-suite/interpreter app.c \
    bip-pq-suite/interpreter/build/hash_cells.o \
    bip-pq-suite/interpreter/build/libregister_script.a -o app
```

Include `hash_cells.h` and supply an `RsCellStore` with synchronous
`put`, `get`, and `clear` callbacks. For example, a host that has
initialized `store` can reserve 35 stack cells as follows.

```c
RsWorkspace *workspace = rs_workspace_create_hash_cells(35, &store);
```

Check the constructor result before use. Pass the workspace to the
ordinary `rs_verify` entry point, reuse it across verifications on the
worker, and release it with `rs_workspace_destroy`. The runner copies
the callback table. Keep the store context alive until the workspace is
destroyed. The reserve can range from zero to 1,000. Both registers and
stack cells use the hash-backed representation. [Core embedding API](README.md#embedding-the-vm)

## Cell storage and integrity

Up to 32 bytes stay inline, including a full SHA256 digest. For a
33–520-byte value the trusted device keeps its exact length and SHA256
digest, and sends the value to the store under that digest. The length
determines which representation to read. Releasing a stack cell reuses
its length entry for the free list.

A read fetches into trusted scratch. The verifier checks the returned
length and recomputes the digest locally before exposing the bytes to an
instruction. Its `RsVerifier.digest` must supply trusted SHA256 when a
large value is used. The backing medium may return arbitrary data. The
host's transport callbacks must obey the C buffer bounds and lifetimes.

The scratch holds the two largest scalar operands (2 × 520 bytes).
Valid `HASH` and `CHAIN` vectors total at most 1,024 bytes, and `JOIN`
outputs at most 520. The other valid `CHAIN` operands fit inline.
The interpreter reuses the scratch at the next instruction. Reads can
therefore hold multiple authenticated values at once, including when
the result overwrites a source register or reuses a popped stack slot.

Give each active workspace its own storage namespace. An adapter may
deduplicate identical values. It must retain stored values until
`clear`, which the verifier calls once on exit if it attempted any
write. A run that produces many distinct intermediate values can
therefore store more than 1,015 objects off device. Storage I/O and
local integrity checks affect verification latency. The VM's hash counters
measure hashing performed by Script.

## Workspace size

| Reserved stack cells | Hash-backed workspace on arm64 |
| ---: | ---: |
| 0 | 5,656 B |
| 35 | 6,776 B |
| 1,000 | 37,656 B |

These are allocation requests at creation, before allocator overhead.
Each of the 15 named registers and each reserved stack cell occupies
32 payload bytes. The runner also reserves 1,040 bytes for authenticated
operands. [Core workspace bookkeeping](README.md#memory-bound)

The published 199-byte FIPS verifier with its 8,222-byte witness reached
35 live stack cells. With a reserve of 35, its hash-backed workspace
occupies 6,776 bytes throughout the verification. The file-backed
adapter performed 24 writes (1,564 payload bytes) and 539 reads
(31,850 payload bytes).
[Signed fixture](../demo/vectors/fips205_scalar_199_spend.json)

## Errors and testing

If `rs_verify` returns false, check `rs_workspace_error`. Allocation
failure, backend failure (including missing data or failed cleanup),
and a wrong nonzero length or SHA256 digest have distinct status from a
script rejection. A host treating these as local errors should propagate
them before classifying the spend. The other verifier callbacks continue
to report their operational failures through the host context.

The differential runner includes a file-backed adapter. This command
runs the signed fixtures and the rest of the suite with no reserved stack
cells and a private temporary directory for external values.

```sh
make -C bip-pq-suite/interpreter check CONFORMANCE_FLAGS='--off-device --prealloc 0'
```

Use the same flags with `check-native` to exercise native cryptography.

A device with a smaller trusted memory budget could keep one Merkle root
or one session-authenticated ticket per slot. The design note compares
their memory costs, proof traffic, and replay rules.
[Alternative memory profiles](memory-profiles.md)

[Store API](hash_cells.h) · [File-backed adapter](conformance.py)
