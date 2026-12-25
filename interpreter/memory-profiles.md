# Alternative memory profiles for the archived flat leaf

This study uses the [flat interpreter](https://github.com/JeremyRubin/regscript/blob/6a7337985f23d0e1b975a54a7aa93aa19fca4c2d/interpreter/README.md) at `6a7337985f`. The current [hash-backed runner](hash-cells.md) keeps bank entries resident.

One 32-byte Merkle root could replace the local digest table for 1,015
off-device slots. Each read would then need ten sibling hashes. A
session with one authentication tag per value sends fewer bytes per read
and keeps a ticket for every slot. The implemented C runner instead
keeps short values or their SHA-256 digests in a local table.
[Archived hash-backed cell runner](https://github.com/JeremyRubin/regscript/blob/6a7337985f23d0e1b975a54a7aa93aa19fca4c2d/interpreter/hash-cells.md)

| Profile | Trusted state for the 1,015 slot payloads | What an external read returns |
| --- | --- | --- |
| Flat hash table (implemented) | 32,480 B at full reserve, holding values up to 32 B or their SHA256 digests | Value bytes for a spilled slot |
| Merkleized | One 32 B root | Value and ten sibling hashes (320 B of proof) |
| Signed session | 4,060 B of 32-bit tickets, one 4 B counter, a 32 B key, and a 32 B ID when reusing the key | Value and one 32 B HMAC tag |

The alternatives assume all nonempty values can live off device. The table
counts payload or authentication state only. The verifier still needs its
stack order, slot allocator, execution state and trusted operand scratch.
Keeping the current order and length/free-list arrays costs another
2,000 B and 2,030 B respectively. An implementation must keep each verified
operand available until its instruction consumes it, including when the
destination reuses a popped slot. Missing data, failed authentication, or
failed storage are local verification errors. These profiles would require
new storage interfaces and would leave Script, witness encoding, and work
charges unchanged. [Archived workspace](https://github.com/JeremyRubin/regscript/blob/6a7337985f23d0e1b975a54a7aa93aa19fca4c2d/interpreter/README.md#memory-bound)

## Merkleized cells

Assign the 15 registers to leaves 0–14 and the 1,000 physical stack cells
to leaves 15–1,014 of a complete, ordered binary tree. The last nine leaves
are padding. Reordering stack indices preserves the tree positions of
the corresponding physical cells. One concrete encoding uses the following hashes,
where `u16be` is a two-byte big-endian integer.

```text
leaf(v)             = SHA256(0x00 || u16be(len(v)) || v)
branch(left, right) = SHA256(0x01 || left || right)
empty[0]            = leaf(empty byte string)
empty[h+1]          = branch(empty[h], empty[h])
initial_root        = empty[10]
```

Start every verification with this known root. A read requests a value
of at most 520 bytes and ten 32-byte siblings in leaf-to-root order.
At level `h`, bit `h` of the requested slot ID determines whether the
running digest is the left or right child. Release the bytes to the VM
only after the computed root equals the device's current root. The ordered
path binds the value to its physical slot. [Merkle hash domain separation](https://datatracker.ietf.org/doc/html/rfc9162#section-2.1.1)

To overwrite a slot, ask the store for its old leaf digest and the ten
sibling hashes. Check those hashes against the current root, then use
the same siblings to compute the root with the new leaf. Save the new
root only after the old root matches and the store accepts the write.
An uncached overwrite receives 352 bytes of hashes and needs just two
running digests. A pop can leave the leaf in place because the local
stack marks the slot unavailable until the next authenticated write.

## Signed-session cells

Each stored value gets a ticket `n` unique within one verification.
The device keeps the current ticket for each live physical slot. Ticket
zero represents the empty value. The same device issues and checks the
records, so a symmetric message authentication code is sufficient. For a
secret 32-byte storage key `K` and a 32-byte session ID `S`, one encoding
is given below. The quoted label is ASCII, and both integers are unsigned
and big-endian. [HMAC construction](https://datatracker.ietf.org/doc/html/rfc2104#section-2)

```text
tag = HMAC-SHA256(K, "RS/cell/v1" || S || u32be(n) || u16be(len(v)) || v)
```

- **Write.** Take the next nonzero ticket from one counter shared by all
  slots in this execution. Send `(n, v, tag)` to the session's store.
  Install `n` in the destination slot after the store accepts the record.
  Spend each ticket at most once, including on failed write attempts.
- **Read.** Request the ticket in the device's slot table. Fetch at most
  520 value bytes into trusted scratch. Recompute the tag with the
  **locally expected ticket**, the actual bounded length and the returned
  bytes. Compare the full tag in constant time before using the value or
  its length in Script. If lengths are also kept locally, check for equality.
- **Copy, pop and overwrite.** A copy may share a ticket because each
  record is immutable. A pop drops the slot's reference. Reusing the slot
  for new bytes assigns a fresh ticket. A tag from an older write fails
  verification against the new ticket. The store must retain each record
  while any live slot references it and can clear the session on exit.

A global counter gives new objects unique names. The per-slot table
identifies which object is current for each slot. If an alternative issues
tickets from independent per-slot counters, its tag must also bind the
physical slot, and its counter must survive freeing and reusing that slot.

Under the flat leaf's work limit there are at most 16,000,656 dispatches and at
most two value writes per dispatch, including both halves of `MUL`.
Issuing a ticket on every write fits in 24 bits (3,045 B for a packed
table). The example uses 32 bits and forbids wraparound. [Work accounting](../register-script.md#work-accounting)

### One key across executions

A device can draw a fresh secret `K` for every invocation and use a fixed
zero `S`. Alternatively it can provision **one dedicated storage key** and
use a fresh 256-bit random `S` for every invocation. A trusted, durable
run counter encoded in 32 bytes can also supply `S` if its values remain
unique under that key across workers, restarts and restores. Discard the
per-run state on success or failure. A retry starts a new session.

The program and witness can label a session. Identical bytes can run in
different transactions or inputs and produce different `SIGHASH` results.
A deterministic session name would require proving that each reuse of
`(K, S, n)` denotes exactly the same value. To bind a session to
the public witness bytes, for example, set
`S = SHA256("RS/run/v1" || fresh_nonce32 || SHA256(serialized_input_witness))`.
The serialized witness already includes the program. The nonce supplies
freshness even on an exact retry. The secret key supplies authenticity.
