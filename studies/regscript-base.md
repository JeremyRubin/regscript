# RegScript Base

RegScript Base is a proposed reference semantics for Register Script. Each
derived opcode has a definition written as a smaller register program,
called its *context*. A validator could run the context literally. The C
interpreter could keep its direct implementation once we prove that both
compute the same public transition. A spend commits to ordinary RegScript
bytes and pays the ordinary tariff in either case.

## Where expansion stops

One candidate kernel has fixed-size bit registers, constants, indexed bit
loads and stores, NAND, conditional choice, bounded repetition, and
return or fail. Registers start initialized, indices are checked, and
each context declares its scratch size and iteration bounds. Represent a
variable-size byte string by storage plus a checked length. This basis is
deliberately small enough to audit. For example, a full adder can be
built from NAND gates, and a fixed rotation can be wired by selecting
bits. A first, more convenient proof target can keep SHA-256 primitive
and reuse the same higher-level contexts.

A context is a closed RegScript-family program over this basis and
previously defined operations. It has private registers and explicit
arguments and results. These are internal definitions supplied with the
language. They need no witness-supplied code, recursive CALL instruction,
or new leaf version. Assign primitive operations rank zero and require
each definition to call only lower ranks. This makes expansion finite
even when a counted loop invokes the same definition many times.

Scope starts at the decoded instruction boundary. The existing verifier
authenticates the original leaf and handles wire parsing, structural
admission and control flow. Its adapter resolves operands in draft order,
including any bank effects, and exposes the permitted stream or
transaction inputs to the context. The adapter must itself be covered by
the equivalence argument. Pure computations can take byte arguments.
Stateful opcodes need explicit effects, such as the next stream cursor,
bank update or signature site. SIGHASH needs the transaction service
bound to the original leaf and site. A smaller arithmetic kernel alone
cannot supply that information. Covering the entire ISA requires a
definition or an explicit environmental primitive for every operation.

## Three definitions worth proving first

| Operation | Context body | Boundary case for the proof |
| --- | --- | --- |
| CHAIN | Given the expanded prefix segments, state and bounds, iterate from start inclusive to end exclusive. Hash the prefix, fixed-width big-endian counter and current state, in that order. Keep the first n digest bytes after **each** round. | Equal bounds return the input state. Segment limits, width checks and the setup debit still apply. |
| PATH | Obtain the initial node from its scalar source or the stream. Apply the optional height-zero leaf hash. For each sibling in stream order, use the current index’s low bit to order the children, shift the index right, then hash the prefix, encoded height, shifted index and ordered children. Truncate at every hash. | At depth zero the optional leaf hash and optional initial stream read still apply. High index bits survive into parent addresses. |
| SHA-256 | Traverse the input segments as one byte sequence. Append the padding bit, zeros and 64-bit big-endian original bit length. For each 512-bit block, decode big-endian words, expand the schedule and execute 64 rounds using rotations, shifts, Boolean functions and addition modulo 2³². Feed the working words back into the chaining state and serialize the final words big-endian. | Lengths 55 and 56 bytes straddle the one-block padding boundary. Empty segments or a segment boundary inside a word must give the same digest as the contiguous message. |

SHA-256 makes the layering concrete. A PATH invocation can expand to
several hash contexts, each to a block loop, each round to word
operations, and each word operation to bit operations. A streaming
definition also avoids requiring a RegScript value large enough to hold
an entire concatenated preimage. These are candidate definitions. Their
register layouts, exact bounds and executable bodies remain to be written.
[Opcode definitions and tariffs](../register-script.md) ·
[Existing hash routine experiments](hash-routines.md)

## What equivalence would establish

Fix a leaf version, an admitted instruction, related caller states, and
host services satisfying the same contracts. For **every** initial budget
and witness stream, replacing the C handler by the expanded context must
give the same verifier outcome. On successful return the caller must see
the same live registers, banks, stream position, signature site and
remaining budget. Include public accounting counters and any failure
observations promised by the verifier API. Private scratch layout and
the number of bit operations are implementation details.

Charge each outer opcode at its specified debit points. A private loop
has a separate termination bound and consumes no extra consensus ticks.
For example, PATH debits its loop before hashing, and uses the parent
message price even for the optional leaf hash. Charging every expanded
instruction as an ordinary dispatched opcode could reject a valid spend
at the exact budget boundary. Operational host errors must also retain
their fatal/error classification under the host contract.
[Hash charges](../register-script.md#work-accounting) ·
[C verifier interface](../interpreter/register_script.h)

The existing Lean lemmas `chain_eq` and `path_eq` relate the modeled C
round loops to the reference folds under their guards and a supplied hash
context. The C proof harnesses separately cover dispatch, operands,
charges and callback behavior. A first new theorem would relate execution
of a concrete RegScript Base CHAIN body to that same reference fold.
Compose the results, then lift the equality through the caller adapter.
Repeat for PATH. Replacing the supplied digest requires another theorem
relating the bit-level body to mathematical SHA-256 and a matching
contract or proof for the C digest provider. The optional accelerated
chain callback has its own contract as well.

Finally, induct on definition rank and on the original verifier’s bounded
execution to substitute proved contexts throughout a spend. Full-verifier
equivalence also depends on the shared admission and host boundaries.
The current proofs give starting lemmas for this construction. No
RegScript Base interpreter, opcode coverage proof or C equivalence theorem
is claimed here.
[Lean round equivalences](../lean/RegScript/ReleaseHashRounds.lean) ·
[C opcode proof coverage](../interpreter/proofs/README.md)
