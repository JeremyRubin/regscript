```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: P2MR Register Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

This BIP defines Register Script, a spending language for a new
Pay-to-Merkle-Root (P2MR) leaf version. Wallets can use one instruction
set to verify different signature schemes, including post-quantum
schemes. A 157-byte program verifies a standard 7,856-byte
SLH-DSA-SHA2-128s signature on the transaction digest. A block-height
check for height 1 adds two program bytes.

Programs read witness bytes in order and use registers and declared
memory for intermediate values. Counted loops and shared routines let
them reuse code. Each Register Script input has its own work budget.
Reserving more work than its physical weight covers increases the
transaction’s effective weight.

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

BIP 360 defines an output that commits to a tree of spending programs.
Tapscript's signature opcodes use BIP 340 Schnorr with 32-byte public keys.
With Register Script, a wallet can put a hash-based verifier in a leaf.
A wallet might normally sign with a one-time Winternitz key and keep a
reusable SLH-DSA key for transaction replacement or backup recovery.
Both paths use the same leaf version. Other signature verifiers can use
it if they fit the instruction set and resource limits.
[BIP 360](https://bips.dev/360/) · [BIP 342 signature opcodes](https://bips.dev/342/#rules-for-signature-opcodes) ·
[Two-branch wallet policy](p2mr-hybrid-signatures.md)

SLH-DSA verification repeatedly advances hash chains and combines
sibling hashes to compute Merkle roots. Counted loops encode the repeated
instructions once. Named registers let each round read the public seed
and update the current digest directly. The verifier reads the standard
signature in order from one witness stream. The complete witness in the
depth-one example takes 8,052 bytes without an annex.
[Hashing and Merkle paths](#hashing-and-merkle-paths) ·
[SLH-DSA example](slh-dsa-sha2-128s-script.md#test-vector-and-reference-implementation) ·
[Signed timelock examples](#signed-spending-policy-examples)

A short program can describe a large number of hash operations. Nodes
check the storage declarations against a fixed memory limit and charge
for the decoded program size and the work its instructions perform.
An input cannot borrow unused work from any other input. The block
weight limit includes the cost of extra reservations.
[Storage and routine rules](#declared-memory-and-shared-code) ·
[Work accounting](#work-accounting)

## Specification

[Language and execution](#language-and-execution) · [Assembly](#assembly) ·
[Tokens and operand types](#tokens-and-operand-types) ·
[Execution rules](#execution-rules) · [Instructions](#instructions) ·
[Transaction fields and streaming SHA-256](register-script-introspection.md) ·
[Encoding and operands](#encoding-and-operands) ·
[Costing and static analysis](#costing-and-static-analysis)

### Language and execution

RegScript lets wallets express spending rules as compact **programs**
that nodes can run within fixed limits on memory and work. Consensus
defines the available operations and their costs. A wallet can use
those operations to implement a new signature verifier without
changing the consensus rules.

A P2MR output commits to a tree of programs, each describing one way
to spend the coin. The spender reveals a program, proves it belongs
to the tree and supplies a **witness stream** containing the data to
check. For example, a program can use an embedded public key to
verify a signature from the stream over a digest of the spending
transaction.

Reading the stream in order lets a program verify a long signature
one piece at a time. A **register** is a named location for a single
byte string, such as a running hash. A **memory region** holds a
collection of byte strings. A node can determine the program's
[memory layout](#declared-memory-and-shared-code) before execution.

A program can describe a repeated calculation once. Each repetition
draws on the input’s [work budget](#work-accounting).
[Ordinary execution](#entry-and-exit) succeeds only if the program
finishes within budget, passes every check and consumes the entire
witness stream.

### Assembly

We first specify the abstract grammar of RegScript and the meaning
of its instructions. [Encoding and operands](#encoding-and-operands)
then defines the byte representation used for consensus.

Write the optional `BUDGET` first, then any memory declarations and
routines. The final block, `MAIN`, is the entry point. Enclose blocks
in braces. Use a semicolon after each ordinary instruction, each
`CALL` and each declaration without a body.

A trailing `!` marks an **assembler directive**. The assembler resolves
`CODEBLOCK!` labels and expands `DATA!` and `DEADCODE!` into ordinary
instructions. The directives have no opcodes of their own. Instructions
such as `REPEAT` and declarations such as `BUDGET` and `ROUTINE` keep
their plain names.

Mnemonics and register names are case-insensitive. Whitespace
separates tokens and can include newlines. A comment starts with
`#` and runs to the end of the line.

In the grammar below, quoted text is literal. Outside quotes,
square brackets mark an optional part, braces mark zero or more
repetitions and `|` separates alternatives. For example, the rule
for `block` puts zero or more statements between literal braces.

```text
program     = [budget] {memory-decl} {routine} "MAIN" block
budget      = "BUDGET" amount-CU ";"
memory-decl = "EMPTY" memory-type region-slots [cursors] ";"
            | "FILL" "(" "0" ")" fixed-type region-slots [cursors] ";"
            | "FILL" "(" empty-string ")" variable-type region-slots [cursors] ";"
cursors     = "CURSORS" "(" cursor-id {"," cursor-id} ")"
memory-type = fixed-type | variable-type
routine     = "ROUTINE" routine-id reg-list "RETURNS" reg-list definition
reg-list    = "(" [reg {"," reg}] ")"
definition  = nonempty | "=" previous-routine-id ";"
block       = "{" {statement} "}"
nonempty    = "{" statement {statement} "}"
statement   = instruction ";"
            | "DATA!" label hex ";"
            | "DEADCODE!" label nonempty
            | "CODEBLOCK!" label nonempty
            | "IF" word-source block ["ELSE" block]
            | "REPEAT" "(" "0..=" last ")" nonempty
            | "CALL" routine-id arguments call-mode ";"
            | batch
batch       = "BATCH" "{" batch-call {batch-call} "}"
batch-call  = "CALL" routine-id arguments "CLOBBER" ";"
arguments   = "EXEC" | "ARGS" argument {argument}
argument    = hex | cursor-argument
call-mode   = "CLOBBER" | "RESTORE"
```

The `nonempty` rule requires at least one statement in a routine
body, `CODEBLOCK!`, `DEADCODE!` or `REPEAT`. The `MAIN` block and either arm of
an `IF` can be empty. The `instruction` rule covers ordinary
instructions from the [instruction tables](#instructions). The
grammar lists calls and block forms separately. See
[Shared code](#shared-code) for calls inside routines.

Before emitting a spending program, the assembler must run the
[structural scan](#structural-scan) on the final bytes. Reject a
scan failure or any `SUCCESS` marker, including in unused routines
and unselected branches. A disassembler can still display such
programs and identify the marker. The [consensus rule for
`SUCCESS`](#scan-for-success) applies to the encoded program.

The [playground](web/editor/reference.md#assembler-directives)
provides three additional directives outside this grammar. `UNROLL!`
generates repeated instructions at assembly time. `ASSERT!` checks
the final layout without emitting bytes. `RAW!` inserts
bytes or supplies an entire encoded program. The playground also
accepts [typed byte literals](web/editor/reference.md#byte-literals)
as shorthand for hex. The playground checks
the final bytes and can apply stricter diagnostics than the
consensus scan.

### Tokens and operand types

The [assembly grammar](#assembly) uses the following tokens for
literals, names and declarations. For instruction arguments, see
[operand types](#operand-types) and [scalar and vector sources](#scalar-and-vector-sources).

| Token | Meaning |
| --- | --- |
| `hex` | `0x` followed by pairs of hexadecimal digits. Bare `0x` is the empty byte string. |
| `reg` | One of `r0` through `r14`. |
| `dest` | A `reg` or `push(m0)`. The push requires a free slot in `m0`. |
| `label` | `@` followed by a case-sensitive name of ASCII letters, digits and underscores, beginning with a letter. |
| `region-id` | A region ID `m0` through `m63` in the active layout. A memory instruction with both short and extended forms also accepts `long:mN` to request its extended form. |
| `routine-id`, `cursor-id` | A declared routine `f0` through `f254` or a declared cursor `c0` through `c254`, respectively. IDs are zero-based decimal numbers. |
| `previous-routine-id` | The immediately preceding routine ID. |
| `region-slots` | A memory region ID followed by a positive decimal capacity in brackets, such as `m0[16]`. |
| `fixed-type` | `uN` declares exactly `N` bits per entry, from `u8` through `u4160` in steps of eight bits. |
| `variable-type` | `bytesW*` declares at most `W` bytes per entry, from `bytes1*` through `bytes520*`. |
| `empty-string` | The initializer token `z""` for a variable-width memory region. |
| `amount-CU` | A decimal number with the suffix `CU`, from `0CU` through `4000000CU`. |
| `last` | Last ordinal in 0–255. |
| `cursor-argument` | A cursor ID such as `c0`, optionally followed by `=`, `+=` or `-=` and a nonnegative decimal integer. Absolute ages fit uint32 and signed deltas fit int32. |

#### Reading the instruction tables

In an instruction table, replace each `(name:type)` with an operand
of that type. For example, write `READ (dst:dest) (count:u8<1..=255>)`
as `READ r0 1;`. In `REPEAT(0..=(last:u8)) { … }`, keep the outer
parentheses and the braces, as in `REPEAT(0..=3) { READ r0 1; }`.

Angle brackets bound a number. Square brackets after a type give
the allowed byte lengths. A double underscore fixes the byte length
of a resolved scalar.

| Notation | What it requires |
| --- | --- |
| `u8<1..=255>` | A number from 1 through 255. `READ r0 0x10;` reads 16 bytes. |
| `hex[0..=520]` | One of `hex[0]`, `hex[1]`, …, `hex[520]`, where `hex[n]` has exactly `n` decoded bytes. A literal argument to `CALL` has this type. |
| `scalar[0..=8]` | A source that resolves to 0 through 8 bytes. |
| `scalar__8` | A source that resolves to exactly 8 bytes. |

The range operator `..=` includes the upper bound, as in
`REPEAT(0..=8)`. A [program slice](#naming-program-bytes) uses
offsets with an exclusive end. For example, `@data[0..520]` selects
the 520 bytes at offsets 0 through 519.

In `CHAIN` and addressed `PATH`, the digest width `n` comes from the pair
`w:n`. Width checks use the bytes supplied by the source. For example,
`b1` supplies one byte, so it fails the `scalar__8` check in
`PACKCOMPACT`. As a `word-source` in `ADD`, it supplies the word for 1.

Square brackets around a whole clause mark it optional. For
`[PAD (out:u8<1..=255>)]`, omit the clause or write `PAD` followed
by a number from 1 through 255. Brackets within an assembly operand
such as `bytes[i]`, `m0[2]` or `@data[0..8]` are literal.

#### Operand types

| Operand type | Accepted forms |
| --- | --- |
| `u8` | An unsigned number from 0 through 255 in decimal or hexadecimal. |
| `entry-age` | An unsigned 32-bit immediate, a register holding an eight-byte word, a loop-relative form such as `i+2`, or a `cursor-argument`. See [memory ages](#memory-instructions-and-operands) for all forms and bounds. |
| `scalar` | One [byte-string source](#scalar-and-vector-sources). |
| `word-source` | A scalar interpreted as an [eight-byte arithmetic word](#arithmetic-and-comparisons). Register and memory values must be exactly eight bytes. Small constants, the empty string literal, zero strings and `i` supply words directly. |
| `reduction` | One of the six modes in [Byte reductions](#byte-reductions). |
| `reduction-source` | A `u8` to repeat across all positions, or a `scalar` of exactly the same length as the left input. |
| `slice-source` | A scalar spelled as a register, `bN`, `z""`, `zN` or `i`. Use `BREAD` to load a memory entry into a register before slicing it. |
| `slice-unit` | `bits`, `bytes`, `bits[i]` or `bytes[i]`. The indexed forms require an active loop. |
| `byte-unit` | `bytes` or `bytes[i]`. |
| `program-offset` | An unsigned 22-bit byte offset, a label naming its start, or a numeric label property. |
| `program-length` | A byte count from 1 through 520, given as a number or a numeric label property. |
| `program-range` | A label on a `CODEBLOCK!` or the payload of `CONST`, `DATA!` or `DEADCODE!`, optionally followed by a half-open byte range. For example, `@data[2..5]` selects bytes 2, 3 and 4. |
| `vector` | Zero or more scalar or `pop(m0):N` operands, with at most 64 expanded segments. |
| `equality-source` | A scalar or a hex literal of 0–255 bytes. |
| `word-format` | `scriptnum`, `ule` or `ube`. |
| `width-pair` | `w:n` in decimal, with address width `w` in 1–8 and digest width `n` in 1–32, both in bytes. |
| `path-mode` | `node:depth` or `leaf:depth`, with decimal depth in 0–127. |
| `initial-value` | A scalar containing the initial `n`-byte value of `CHAIN` or addressed `PATH`, or `witness` to read that value from the stream. |
| `chain-start` | A scalar of at most eight bytes or `rN[i]` for one byte at the innermost loop ordinal in register `rN`. |
| `stream-state` | `IV` (also written `z""`) or a register or memory selector for a [serialized SHA-256 context](register-script-introspection.md#state-encoding). |
| `tx-field` | A [transaction field](register-script-introspection.md#indexed-transaction-fields) such as `INPUT_AMOUNT` or `LOCKTIME`. |
| `hash-type` | A [signature hash type](#signatures-and-timelock-layouts) given by name, numeric byte or register, with an optional [`CODEPOSITION` suffix](#transaction-signatures). |
| `string-id` | A name in the `SPECSTR` table or an unsigned 64-bit integer in decimal or hexadecimal. |
| `curve-name` | `secp256k1` or `P-521`. |
| `curve-field` | A big-endian hex literal of 1–66 bytes. All six fields in one explicit curve load must have the same length. |
| `argument` | A hex literal of 0–520 bytes or a `cursor-argument`. |

#### Scalar and vector sources

A **scalar** is a single byte-string source. In assembly, `bN` names
a one-byte constant and `mN` names a memory region. For example,
`MOVE r0 b3; PUSH m0 r0;` appends the byte `03` to region `m0`.
The scalar `m0[0]` then reads that byte.

| Scalar operand | Value |
| --- | --- |
| `r0` through `r14` | The contents of the named register. |
| `b0` through `b15` | One byte with the given value, from 0 to 15. |
| `z""` | The empty byte string. |
| `z2` through `z8`, `z12`, `z16`, `z24`, `z32`, `z48`, `z64`, `z128`, `z256` | The suffix gives the number of zero bytes. Use `b0` for one zero byte. |
| `i` | The innermost active loop ordinal as one byte. |
| `mN[0]` through `mN[5]` | The value at that age in memory region `N`. Age zero is the newest entry. |
| `mN[i]` | The value at age `i` in memory region `N`. |
| `mN[oldest+i]` | The value at age `count − 1 − i` in memory region `N`. Ordinal zero selects the oldest live entry. |

An ordinal source requires an active loop. A memory source requires
a live entry in one of the first eight regions. A **vector** is a
space-separated list of zero or more scalar or `pop(m0):N` operands.
A scalar contributes one segment, even if it is empty. The operand
`pop(m0):N` removes the newest `N` entries from region `m0` and
contributes them in oldest-to-newest order. Resolve operands from
left to right before writing the result. The expanded vector has
at most 64 segments.

By default, concatenate the segments in order. For `JOIN` and
`SHA256STREAM`, the optional `FRAMED` keyword prefixes **each
expanded segment** with its byte length as an eight-byte little-endian
word. This includes empty segments and each entry in a grouped pop.
An empty vector contributes no bytes. No selector count, state or call
boundary enters the serialization. [Framing examples](register-script-introspection.md#framing)

### Execution rules

The program directory determines the initial [memory layout](#declared-memory-and-shared-code)
and which [routines](#shared-code) are available. All routines share
the witness stream, memory regions, cursors and work budget with `MAIN`.

#### Entry and exit

The machine starts with fifteen empty registers, the initial memory
contents of the selected layout and curve P-521. Each register can
hold one byte string of at most 520 bytes. Witness reads start at the
beginning of the stream and advance its cursor. Reading past the end
or producing a value over 520 bytes fails.

After authentication, if the [structural scan](#structural-scan)
finishes without a `SUCCESS` marker or error, execute `MAIN`.
A failed check, invalid operand, unavailable value or unaffordable
charge rejects the spend. At ordinary exit, the witness stream
must be exhausted. Registers and memory can retain values.
Use `VERIFY` or another checking instruction to enforce a condition
computed by the program.
[Witness and leaf framing](#witness-and-leaf-framing)

#### Values and notation

`||` concatenates byte strings. `LE(x,n)` and `BE(x,n)` encode an unsigned
integer as exactly `n` bytes in little-endian and big-endian order,
respectively. Both fail on overflow. A numeric word is `LE(x mod 2^64,8)`.

Bit offsets count from the most significant bit of the first byte.
`JOIN_BITS` and the address fields of `CHAIN` and addressed `PATH`
interpret unsigned byte strings in big-endian order, with the empty
string representing zero. Arithmetic on offsets, lengths, widths,
counts and work balances is exact.

<a id="declared-deques-and-shared-code"></a>

#### Declared memory and shared code

Declare up to 64 memory regions followed by up to 255 routines.
Region and routine IDs advance from zero in declaration order. Main
may be empty. An optional `BUDGET` declaration comes first and
specifies the input’s absolute compute allowance.

With no memory declarations, the program has one empty region `m0`
with **1,000 slots**. Each slot can hold any register value, including
the empty string and values up to 520 bytes. This default applies
even when the program declares routines. It permits all ordinary
memory operands, including `push(m0)`, inline reads and `pop(m0):N`.

The first memory declaration replaces the entire default layout.
Only explicitly declared regions can have cursors.

The assembler checks direct and inline memory operands against the
active layout, including in unused routines and unselected arms.
For encoded programs, a reference to an undeclared region fails
on execution. The [structural scan](#structural-scan) also checks
cursor bindings before execution.

In `FILL(0) u8 m0[3];`, the brackets give the capacity. The region
has three one-byte slots. In `MOVE r0 m0[2];`, the brackets give
the age. Here age 2 selects the oldest of the three entries.

A memory region is a named sequence of live entries with a declared
capacity. A fixed-width entry occupies exactly the declared width.
A variable-width entry accepts zero through its declared maximum
bytes. The type and initializer determine which entries start live.

| Declaration | Initial live entries |
| --- | --- |
| `EMPTY (type:fixed-type) (slots:region-slots);` | None. Each value has width `N/8` bytes. |
| `EMPTY (type:variable-type) (slots:region-slots);` | None. Each value has at most `W` bytes. |
| `FILL(0) (type:fixed-type) (slots:region-slots);` | All slots live, each with `N/8` zero bytes. |
| `FILL(z"") (type:variable-type) (slots:region-slots);` | All slots live, each with the empty byte string. |

##### Program-wide cursors

Any declaration above can include `CURSORS(...)` before the final
semicolon to name one or more positions in that region. Number
cursors consecutively from `c0` through at most `c254` across the
whole directory. Each cursor belongs to its declared region for
the entire execution.

```text
FILL(0) u8 m0[3] CURSORS(c0, c1);
ROUTINE f0() RETURNS () {
    BWRITE m0 c0+=1 r0;
}
MAIN {
    CONST r0 0x2a;
    CALL f0 EXEC CLOBBER;
    BREAD r1 m0 c0;
    VERIFY_EQUAL r1 0x2a;
    BREAD r1 m0 c1;
    VERIFY_EQUAL r1 0x00;
}
```

An entry's **age** is the number of newer entries in its region.
Each cursor stores an age, initialized to zero once at program entry.
In this example the call moves `c0` to age 1 and writes there. Main
reads back the same entry. The independent cursor `c1` still reads
age 0.

| Operand | Age used for the access and remembered afterwards |
| --- | --- |
| `c0` | Current age |
| `c0=17` | Age 17, regardless of the previous age |
| `c0+=2` | Current age plus two, toward older entries |
| `c0-=1` | Current age minus one, toward newer entries |

Apply the assignment **before** the read or write. Use exact
arithmetic. The resulting age must be nonnegative and below the
region's current live count. An empty region may declare cursors,
but accessing one fails until an entry is live. A change in the
live count can leave a remembered age out of range. A subsequent
assignment can bring it back into range before the access.

Use cursor operands as ages in `BREAD` and `BWRITE` or as arguments
to `CALL`. The memory instruction must name the cursor's declared
region. Calls, returns and loop iterations all share cursor state.
Ordinary memory operations leave the numbers unchanged,
even when a push or pop changes which values they address.

<a id="bank-instructions-and-operands"></a>

##### Memory instructions and operands

A region is a deque. Its back is the newest entry (age zero) and
its front is the oldest (age `count − 1`). These names describe
position in the deque, regardless of when an entry was inserted.

| Assembly | Execution |
| --- | --- |
| `BREAD (dst:reg) (region:region-id) (age:entry-age)` | Copy the live entry at that age into `dst`. |
| `BWRITE (region:region-id) (age:entry-age) (src:reg)` | Replace the live entry at that age, preserving count and order. |
| `PUSH (region:region-id) (src:reg)` | Append at the back. Fail if full. |
| `PUSHFRONT (region:region-id) (src:reg)` | Insert at the front. Fail if full. |
| `WRITE (region:region-id) (src:reg)` | Append the value, discarding the oldest entry first if the memory region is full. |
| `POP (dst:reg) (region:region-id)` | Remove the newest entry and write it to `dst`. Fail on an empty memory region. |
| `POPFRONT (dst:reg) (region:region-id)` | Remove the oldest entry and write it to `dst`. Fail on an empty memory region. |
| `COUNT (dst:reg) (region:region-id)` | Write the live count as an eight-byte word. |
| `TRIM (region:region-id) (front:word-source) (back:word-source)` | Read both counts, then discard `front` oldest and `back` newest entries. Fail if the total exceeds the live count. Two zeros keep every entry. |
| `TRIM (region:region-id) ALL` | Empty the region, preserving its capacity and cursor ages. |
| `LOADPATH (region:region-id) (input:word-source)` | [Replace the live entries](register-script-introspection.md#loadpath) with the selected input's authenticated sibling hashes. Require a fixed-width `u256` region of at least 128 slots. |

Enforce width, fullness and age checks before exposing a result.
The destination `push(m0)` appends like `PUSH m0`. A `PUSHFRONT`
into a region of count `n` gives the inserted value age `n` and
preserves every existing age.

A program can use `PUSH` and `POP` at one end and `PUSHFRONT` and
`POPFRONT` at the other. Both ends share one count and capacity.
Either pop can remove the last entry, whichever end supplied it.
A full `WRITE` evicts the front entry, including one just inserted
by `PUSHFRONT`. An eviction is permanent.

Neither form of [`TRIM`](register-script-introspection.md#trim) nor
`LOADPATH` changes the remembered cursor ages. Trimming an empty region
with zero counts or `ALL` succeeds. Discarded slots are inaccessible
until written again. `LOADPATH` starts at slot zero, with the sibling
nearest the leaf at the front. It replaces the live range even in a
full region. A path of depth zero empties the region.

To use a region as a fixed-size array, declare it with `FILL(0)`, for
example `FILL(0) u16 m0[8];`. All eight cells start live and contain
two zero bytes each. Use `BREAD` and `BWRITE` with ages 0–7 as the
array indices. `BWRITE` replaces a value in place, so each age
continues to identify the same cell. Use only indexed reads and writes
to preserve the array’s size and indexing.

| Assembly age | Value |
| --- | --- |
| `n` or `long:n` | The unsigned 32-bit number `n`. |
| `i` or `i+n` | The active ordinal plus `n`, with an offset in 0–63. |
| `n-i` | `n` minus the active ordinal, with `n` in 0–63. |
| `r0` through `r14` | The register's unsigned eight-byte word. |
| `2i` or `2i+n` | Twice the active ordinal plus an offset in 0–31. |
| `cN`, `cN=n`, `cN+=n` or `cN-=n` | The resulting [cursor age](#program-wide-cursors). |

In a loop-relative age, `i` always means the innermost active loop’s
ordinal. If the outer ordinal is 2 and the inner ordinal is 1,
`BREAD r0 m0 i+3;` reads age 4. When the inner loop exits, `i`
refers to the outer loop again.

To use an outer ordinal as an age inside an inner loop, save it
before entering the inner loop. For example, `ADD r4 i b0;` saves
it as the eight-byte word that `BREAD r0 m0 r4;` expects. The
`b0` operand to `ADD` is the numeric constant zero.

A loop-relative age requires an active loop. Every resolved age
must be in the live range. For a memory instruction with a short
form, the assembler accepts `long:mN` to request the extended form.

##### Shared code

`ROUTINE f0(r0, r1) RETURNS (r0, r2) { … }` declares a nonempty body.
The first list names the registers that receive arguments. List them
consecutively from `r0` through at most `r14`. Write `f0()` for no
arguments. The assembler encodes only the length of this list, called
the **arity**. Registers outside the list retain their values on entry.

An alias such as `ROUTINE f1(r0) RETURNS (r1) = f0;` gives the preceding
body another ID with its own argument and result lists. In this example,
`f1` takes one argument in `r0` and inherits the caller's `r1`.

Every routine and alias must declare `RETURNS`. Write `RETURNS ()`
to restore all registers on a `RESTORE` call. Otherwise list the
registers to keep in strictly increasing order, as in `RETURNS (r0, r2)`.

Every `CALL` specifies how to enter the routine and which register
changes to keep on return.

* For arity zero, use `EXEC`. Given `ROUTINE f2() RETURNS () { … }`,
  `CALL f2 EXEC CLOBBER;` enters the routine with the caller's
  registers unchanged.
* For positive arity `n`, use `ARGS` followed by exactly `n` arguments.
  Evaluate them left to right and copy them to consecutive registers
  starting at `r0` before entering the body.
  A [cursor argument](#program-wide-cursors) updates the cursor and
  reads the entry at the resulting age. Later arguments see earlier
  cursor movements. For example, `CALL f1 ARGS c0 RESTORE;` puts the
  entry at the current age of `c0` in `r0`.

The final operand is mandatory.

* `CLOBBER` leaves all register writes visible to the caller, including
  argument assignments and writes by nested calls. It ignores the
  target's return set.
* `RESTORE` is allowed only on a standalone call in main. Save the
  caller's registers before assigning arguments. On return keep the
  final values of the called ID's declared result registers at their
  original indices and restore every other register. An argument left
  in a result register passes through to the caller. Nested calls
  share the same working registers.

Both forms share memory, cursors, witness stream, curve selection,
signature context and work balance with the caller. The routine
inherits the active loop ordinal, if any. On return, resume the
caller at the next instruction with its loop context restored.

Main can call any declared ID. An undeclared target or a `RESTORE`
call inside a routine fails the scan. A routine can call an earlier
stored body using `CLOBBER`, directly or in a batch. Compare body
positions after resolving aliases. A `CLOBBER` call to the same body
or a later one is a [structural `SUCCESS` marker](#scan-for-success),
even in unused code.

For example, this program appends three one-byte values to a memory region
with two slots. The third write evicts the oldest value, so popping
the oldest surviving value gives `0x02`.

```text
EMPTY u8 m0[2];
ROUTINE f0() RETURNS () {
    WRITE m0 r0;
}
MAIN {
    MOVE r0 b1;
    CALL f0 EXEC CLOBBER;
    MOVE r0 b2;
    CALL f0 EXEC CLOBBER;
    MOVE r0 b3;
    CALL f0 EXEC CLOBBER;
    POPFRONT r1 m0;
    VERIFY_EQUAL r1 0x02;
}
```

The next program passes two values from `f0` to `f1` in `r0` and
`r2`. Main keeps `0xcc` in `r1` across both calls. The first call
uses `r1` for an argument and the second uses it for scratch space.

```text
ROUTINE f0(r0, r1) RETURNS (r0, r2) {
    MOVE r2 r1;
}
ROUTINE f1() RETURNS (r0, r2) {
    JOIN r1 r0 r2;
    JOIN r2 r2 r0;
    MOVE r0 r1;
}
MAIN {
    CONST r1 0xcc;
    CALL f0 ARGS 0x11 0x22 RESTORE;
    CALL f1 EXEC RESTORE;
    VERIFY_EQUAL r0 0x1122;
    VERIFY_EQUAL r1 0xcc;
    VERIFY_EQUAL r2 0x2211;
}
```

##### Batched calls

`BATCH` groups a nonempty sequence of `CLOBBER` calls. Execute each
call once in order. Each call uses its target ID's arity and sees
all changes from previous calls. A batch adds no loop level and
leaves the active ordinal unchanged. To repeat the sequence, put
the batch inside a `REPEAT`.

In this example, `f0` writes its argument back to the same region.
The region is full, so each write evicts the oldest entry.

```text
EMPTY u8 m0[3] CURSORS(c0);
ROUTINE f0(r0) RETURNS () {
    WRITE m0 r0;
}
MAIN {
    CONST r0 0x10;
    PUSH m0 r0;
    CONST r0 0x20;
    PUSH m0 r0;
    CONST r0 0x30;
    PUSH m0 r0;
    BATCH {
        CALL f0 ARGS c0+=2 CLOBBER;
        CALL f0 ARGS c0 CLOBBER;
        CALL f0 ARGS c0-=1 CLOBBER;
    }
}
```

| Argument | Age before | Age after | Value passed in `r0` | Contents after `WRITE`, newest first |
| --- | ---: | ---: | --- | --- |
| `c0+=2` | 0 | 2 | `0x10` | `0x10, 0x30, 0x20` |
| `c0` | 2 | 2 | `0x20` | `0x20, 0x10, 0x30` |
| `c0-=1` | 2 | 1 | `0x10` | `0x10, 0x20, 0x10` |

The second call reads age 2 again. The first write changed
which value was at that age. The cursor remembers the number 2
across the write.

### Instructions

The tables below define each instruction's [operands](#operand-types)
and effect. An instruction that returns a value writes it to `dst`
unless stated otherwise.

[Memory instructions](#memory-instructions-and-operands) ·
[Routines and calls](#shared-code) · [Batches](#batched-calls) ·
[Constants and witness reads](#constants-and-witness-reads) ·
[Control flow](#control-flow) · [Registers and destinations](#registers-and-result-destinations) ·
[Byte strings and bitwise operations](#byte-strings-and-bitwise-operations) ·
[Naming program bytes](#naming-program-bytes) ·
[Arithmetic and comparisons](#arithmetic-and-comparisons) · [Byte reductions](#byte-reductions) ·
[Hashing and Merkle paths](#hashing-and-merkle-paths) ·
[Transaction fields](#transaction-fields) · [Transaction signatures](#transaction-signatures) · [Timelocks](#timelocks)

#### Constants and witness reads

| Assembly | Execution |
| --- | --- |
| <a id="op-const"></a>`CONST (dst:dest) (data:hex) [AS (name:label)]` | Store the literal bytes. Execution fails if the payload exceeds 520 bytes. A [skipped literal](#embedding-data) can be larger. |
| `SPECSTR (dst:dest) (id:string-id)` | Store the byte string assigned to `id`. |
| <a id="op-read"></a>`READ (dst:dest) (count:u8<1..=255>)` | Read `count` bytes from the witness stream. Require `1 ≤ count ≤ 255`. |
| `ARG (dst:dest)` | Read a CompactSize length in 0–520 from the witness stream, then read that many bytes. |
| `LOAD32 (dst:dest)` | Read four witness bytes as an unsigned little-endian integer and return its eight-byte word. |
| `LOADCOMPACT (dst:dest)` | Read a shortest-form CompactSize integer from the witness and return its eight-byte word. All uint64 values are allowed. |
| `PACKCOMPACT (dst:dest) (src:scalar__8)` | Require an eight-byte value. Serialize its unsigned value in shortest-form CompactSize. |
| `UNPACK (dst:dest) (src:scalar) (format:word-format)` | Decode bytes in the selected format and return an eight-byte word. |
| `PACK (dst:dest) (src:scalar__8) (format:word-format)` | Require an eight-byte value and serialize it in the selected format. |

IDs 0 through 6 of `SPECSTR` load 32-byte constants. IDs 0 through 5
give the SHA256 digest of the exact ASCII name in the table, without a
terminator. ID 6 gives the two bytes `00 1e` followed by the 30 ASCII
bytes `Bitcoin/P2MR/SLH-DSA-SHA2-128s`. This is the literal
[pure SLH-DSA message prefix](slh-dsa-sha2-128s-script.md#key-and-leaf-commitment).

| ID | Name | Value (hex) |
| --- | --- | --- |
| 0 | `TapLeaf` | `aeea8fdc4208983105734b58081d1e2638d35f1cb54008d4d357ca03be78e9ee` |
| 1 | `TapBranch` | `1941a1f2e56eb95fa2a9f194be5c01f7216f33ed82b091463490d05bf516a015` |
| 2 | `TapSighash` | `f40a48df4b2a70c8b4924bf2654661ed3d95fd66a313eb87237597c628e4a031` |
| 3 | `TapTweak` | `e80fe1639c9ca050e3af1b39c143c63e429cbceb15d940fbb5c5a1f4af57c5e9` |
| 4 | `BIP0340/challenge` | `7bb52d7a9fef58323eb1bf7a407db382d2f3f2d81bb1224f49fe518f6d48d37c` |
| 5 | `RegisterScript/BIP340SCHNORR/expand` | `7acd81ac18e223ca8d38b0292507a73741164a877c2572a8fd358e77d0ed0e06` |
| 6 | `SLH128sPurePrefix` | `001e426974636f696e2f50324d522f534c482d4453412d534841322d31323873` |

IDs 16 through 22 load [40-byte SHA-256 starting states](register-script-introspection.md#initial-and-tagged-states).
ID 16, `SHA256IV`, has the initial SHA-256 words and a byte count of
zero. For each tag ID `t` from 0 through 5, ID `17 + t` appends
`Midstate` to the tag name. Its state has absorbed two copies of the
tag digest without padding, for a byte count of 64.

For example, `SPECSTR r11 TapLeaf;` and `SPECSTR r11 0;` load the
same digest. To compute the tagged hash of a preimage in `r0`, use
`HASH r1 32 r11 r11 r0;`. The two occurrences of `r11` supply the
two copies of the tag digest. An unassigned ID is a structural
[`SUCCESS` marker](#scan-for-success).

For `scriptnum`, `PACK` interprets the eight-byte little-endian word as
a signed two's-complement integer and emits its minimal little-endian
signed-magnitude Script number. `UNPACK` requires a minimal Script
number in the signed 64-bit range and returns the corresponding
two's-complement word. For example, eight `ff` bytes represent −1
and pack to `81`. The minimum value, $-2^{63}$, packs to nine bytes
`00 00 00 00 00 00 00 80 80`.

The formats `ule` and `ube` use unsigned little-endian and big-endian
encoding, respectively. For both, `UNPACK` accepts zero through eight
bytes including padding. `PACK` emits the shortest representation,
with an empty string for zero. An unassigned format fails on execution.
`PACK`, `UNPACK` and `PACKCOMPACT` take their sources as byte strings.

#### Control flow

| Assembly | Execution |
| --- | --- |
| <a id="op-if"></a>`IF (condition:word-source) { … } [ELSE { … }]` | Execute the true body for a nonzero word and the false body for zero. |
| `REPEAT(0..=(last:u8)) { … }` | Execute the body at each ordinal from zero through `last`, inclusive. At most four loops may be active. On return the enclosing ordinal applies again. |
| `VERIFY (src:scalar)` | Fail if boolean conversion returns false. |

`REPEAT` visits the body exactly `last + 1` times. The last ordinal
is in 0–255. Executing a loop with an empty body fails. The
assembler accepts loop bodies of 1–255 bytes. The loop exits
after the visit at `last` without incrementing the ordinal.
[Optional wide body extension](register-script-widerepeat.md)

For `IF`, either arm may be empty. Execute only the selected arm
and continue immediately after both arms. At most 32 conditionals
may be active, independently of the loop limit.

`REPEAT` and `VERIFY` write no result. A comparison, loop ordinal
or `SLICE` with `PAD 8` can feed `IF` directly. To branch on an
arbitrary byte string, use `NOT` and exchange the two arms. To keep
the arms in order, use `BOOLOR r1 r0 z""` or two applications of
`NOT` to convert the input to a boolean word.

#### Registers and result destinations

| Assembly | Execution |
| --- | --- |
| `MOVE (dst:dest) (src:scalar)` | Copy the source value to the destination. Assembly shorthand for unframed `JOIN` with one scalar. |

The fifteen named registers each hold one byte string. The destination
`push(m0)` appends to `m0` in either memory layout. See
[Memory instructions and operands](#memory-instructions-and-operands)
for the other ways to read and write memory.

Use `COUNT` and `BREAD` to inspect a memory region, `BWRITE`
to update a live entry, and `PUSH`, `PUSHFRONT`, `POP` or `POPFRONT`
to add or remove entries.

#### Byte strings and bitwise operations

| Assembly | Execution |
| --- | --- |
| `SIZE (dst:dest) (src:scalar)` | Return the byte length as an eight-byte word. |
| `SIZE (dst:dest) PROGRAM` | Return `word(D)`, where `D` is the byte length of the entire authenticated decoded program. |
| `JOIN (dst:dest) [FRAMED] (segments:vector)` | Concatenate the segments with optional [length prefixes](#scalar-and-vector-sources). Require at most 520 bytes in the complete result. |
| `SLICE (unit:slice-unit) (dst:dest) (src:slice-source) (start:u8) (length:u8) [PAD (out:u8<1..=255>)]` | Extract a field from the source using the units and output width described below. |
| <a id="op-slice"></a>`SLICE (unit:byte-unit) (dst:dest) PROGRAM (start:program-offset) (length:program-length)` | Copy `length` bytes from the authenticated decoded program. |
| `SLICE (unit:byte-unit) (dst:dest) PROGRAM (range:program-range)` | Assemble the same instruction using the selected offset and length. |
| `JOIN_BITS (dst:dest) (high:scalar[0..=8]) (low:scalar[0..=8]) (shift:u8<0..=64>) (out:u8<1..=8>)` | Both sources have at most eight bytes. Return `BE((high << shift) + low,out)` using their unsigned values. Require `shift ≤ 64`, `low < 2^shift`, and `1 ≤ out ≤ 8`. |
| `DIGITS (dst:dest) (src:scalar) (offset:u8) (width:u8<1..=8>) (count:u8<1..=64>)` | Read `count` consecutive unsigned `width`-bit fields of `src`, starting at bit `offset`. Return one byte per field, in order. Require `1 ≤ width ≤ 8`, `1 ≤ count ≤ 64`, and that the fields fit the source. |
| `BYTEREV (dst:dest) (src:scalar)` | Reverse the order of bytes, preserving the bit order within each byte. |
| `XOR (dst:dest) (a:scalar) (b:scalar)` | Apply bitwise XOR as described below. |
| `AND (dst:dest) (a:scalar) (b:scalar)` | Apply bitwise AND as described below. |
| `OR (dst:dest) (a:scalar) (b:scalar)` | Apply bitwise OR as described below. |
| `INVERT (dst:dest) (src:scalar)` | XOR each byte with `ff`. |
| `EQUAL (dst:dest) (a:scalar) (b:scalar)` | Return the boolean result of comparing the byte strings. |
| <a id="op-verify-equal"></a>`VERIFY_EQUAL (lhs:reg) (rhs:equality-source)` | Compare register `lhs` with a scalar source or a hex literal of up to 255 bytes. Fail on inequality. |

`XOR`, `AND` and `OR` align their inputs at byte zero.
Let `n = max(len(a), len(b))`. For each position `i` from zero to
`n − 1`, use `00` for a missing input byte. The result has exactly
`n` bytes, including any trailing zeroes. `INVERT` and `BYTEREV`
preserve the input length. All five instructions operate directly on
the raw bytes, including empty strings and values up to 520 bytes.
For example, `XOR(f0 0f 00, 33)` returns `c3 0f 00`, and
`AND(f0 0f 00, 33)` returns `30 00 00`.
[BIP 441 bitwise operations](https://github.com/bitcoin/bips/blob/master/bip-0441.mediawiki#bit-operation-opcodes) ·
[GSR extended primitives](https://github.com/jmoik/bips/blob/0254e6b5728a657575c1015b79682279bb608914/bip-unknown-extended-primitives.md)

`VERIFY_EQUAL` writes no result.

`SIZE` and `SLICE` accept `PROGRAM` as a special source. It includes
the directory, all stored routine bodies and main. Byte zero is the
directory header, the same origin as for `SIGHASH` with `CODEPOSITION`.
Witness framing, stream, control block, annex and compression data
lie outside this address space. Neither operation on `PROGRAM`
advances the witness cursor.

`SIZE r0 PROGRAM;` returns the same length in a routine as in main.
A routine shared across programs of different sizes can use
`PACKCOMPACT r1 r0;` to obtain the length field for the current
TapLeaf preimage. To construct a successor, first adjust the size
for all bytes removed and inserted, including any changes to internal
length fields, then apply `PACKCOMPACT` to the new size.

For either `SLICE` source, an indexed unit requires an active loop.
Add the innermost ordinal times `length` to `start` to get the
effective offset. Without indexing, use `start` directly.

For a scalar source, use a register, small constant, empty string literal, zero string or
the ordinal. Use `BREAD` to bring a memory value into a register
first. Extract the unsigned field at the effective offset with
the given length, in the selected units. Return it in `out`
big-endian bytes. Require the range to fit the source,
`out ≥ 1`, and the field width to fit `out`. Without `PAD`, the
assembler uses the number of bytes needed for the field width, with
a minimum of one byte in bit mode. Use `PAD` for a zero-length slice
in byte mode to request a nonzero output width.

A `PROGRAM` slice uses byte units without `PAD`. On execution,
require `1 ≤ length ≤ 520` and `offset + length ≤ D`, where `offset`
is the effective offset. Copy the bytes in order, applying the
[execution page rules](#execution-page-reads) to the source range.
The range can include literal data and the slice instruction itself.
For example, this five-byte program copies itself into `r0`.

```text
MAIN { SLICE BYTES r0 PROGRAM 0 5; }    # 00 30 8f 00 05
```

#### Naming program bytes

<a id="op-codeblock"></a>

`CONST … AS @name` names just the literal payload, beginning immediately
after the length field. `CODEBLOCK! @name { … }` names the encoded bytes of
one or more complete statements in main or a routine. Blocks can nest.
Wrapping an `IF`, `REPEAT` or `BATCH` includes its header and entire body.
For a batch this includes the terminator.
Names must be unique across the program. Both annotations emit zero bytes
and have no effect on execution. A slice can read a
literal even if that `CONST` never executes. For example, `@text`
below resolves to byte 7.

```text
MAIN {
    IF z"" { CONST r0 0x616263 AS @text; }
    SLICE BYTES r1 PROGRAM @text 3;
    VERIFY_EQUAL r1 0x616263;
}
```

Omit the length to read the entire named span. A relative range
`@name[lo..hi]` starts at byte `lo` and stops before byte `hi`.
Omitted bounds default to zero and the span's byte length. The bounds
may fall inside instructions. Here `@step` names the five bytes
`00 20 11 3f 00` and the second slice extracts the length operand of `READ`.

```text
MAIN {
    CODEBLOCK! @step {
        READ r0 32;
        HASH r1 32 r0;
    }
    SLICE BYTES r2 PROGRAM @step;
    SLICE BYTES r3 PROGRAM @step[1..2];
}
```

A block can exceed 520 bytes. Each named slice must select 1–520
bytes within its span. For example, use `@body[..520]` and
`@body[520..]` for a 700-byte block. With `bytes[i]`, the assembler
checks the base range. The ordinary runtime rule checks each indexed
read against the entire program.

Either numeric operand can use `@name.start`, `@name.end` or
`@name.length`. These give the absolute start, exclusive end and byte
count. For example, `SLICE BYTES r0 PROGRAM 0 @step.start;` reads the
prefix preceding `@step`, including the directory.

To resolve labels, start with short references. Recompute body sizes
and label boundaries, widening each short slice whose offset or length
exceeds 255. Repeat until no form changes. Each slice can widen only
once. Check range bounds against this final layout.

The bytes preserve only the offset and length. The reference
disassembler generates names such as `@label_1` in order of first
reference. It can name a literal payload with `AS` or wrap complete
statements in a `CODEBLOCK!`. Relative ranges identify bytes within
instructions. Overlapping reads can share a block. Directory reads,
reads spanning multiple bodies and references that would change the
encoded bytes on reassembly keep numeric operands.

##### Embedding data

`DATA! @name 0x…;` is assembly shorthand for
`IF z"" { CONST r0 0x… AS @name; }`. The label covers only the
literal bytes. The expansion counts as an ordinary `IF` for nesting,
size and work limits. Reaching it costs one dispatch tick and leaves
`r0` unchanged.

For example, a program can carry a fragment of a successor program
and copy it with `SLICE BYTES`. The current program need not be able
to execute the fragment. The [scan](#scan-for-success) visits both
arms of every `IF`, even one with a constant condition, but skips
literal payloads. Here `f0` is data. At an instruction boundary it
would signal `SUCCESS`.

```text
MAIN {
    DATA! @fragment 0xf05211;
    SLICE BYTES r1 PROGRAM @fragment;
    VERIFY_EQUAL r1 0xf05211;
}
```

The payload must fit in its enclosing body and the program. It can
exceed 520 bytes because each read copies only the selected range.
For a 700-byte payload, read `@fragment[..520]` and `@fragment[520..]`.

`DEADCODE! @name { … }` lets the author write the payload as instructions.
The assembler encodes the statements using the surrounding declarations
and final program offsets, then embeds those bytes exactly as `DATA!`.
For example, the following program reads just one witness byte. The
second check occupies five bytes, equivalent to `DATA! @check 0x0101c181bb;`.

```text
MAIN {
    READ r0 1;
    VERIFY_EQUAL r0 0xaa;
    DEADCODE! @check {
        READ r1 1;
        VERIFY_EQUAL r1 0xbb;
    }
}
```

The reference assembler checks the enclosed instructions in their
original context. The current program's scan skips the entire payload.
Wrapping instructions in a `CODEBLOCK!` inside `IF z""`
leaves them visible to the scan. A successor that exposes the bytes
as instructions must pass its own scan. Offsets in the copied bytes
still refer to their original numeric positions.

The bytes do not record the author's choice of directive or label.
The reference disassembler shows this exact skipped literal pattern
as `DATA!` with generated names such as `@data_1`.

#### Arithmetic and comparisons

Arithmetic, `IF`, transaction indices, `TRIM` counts and the number
of `PATH TAPBRANCH` steps use word sources. A register or memory
value in a word position must contain exactly eight little-endian
bytes. The constants `b0` through `b15` supply 0 through 15. Both `z""`
and every `zN` constant supply numeric zero. The source `i` supplies
the active loop ordinal. These numeric interpretations leave the
byte strings unchanged in ordinary scalar positions.

For an integer `x`, `word(x) = LE(x mod 2^64, 8)`. Byte operations and
hashes consume these eight bytes directly. `LT`, `MUL` and `MULADD`
interpret each word as an unsigned integer from 0 through $2^{64}-1$.

For example, `ADD r0 b0 b1;` writes `01 00 00 00 00 00 00 00`.
The one-byte mask in `AND r1 r0 b1;` selects the low bit.
`TXGET` returns input and output amounts, `SPENDING_TOTAL` and `TX_FEE`
as words.

`NOT`, `BOOLAND`, `BOOLOR` and `VERIFY` accept arbitrary byte strings.
A string is true if it contains any nonzero byte. Empty and all-zero
strings are false. Both the single byte `80` and the word for 128 are
true under this conversion. Only the latter is a valid register input
to `IF`. The `scriptnum` codec retains its own minimal encoding rules.

`EQUAL`, `NUMEQUAL`, `LT`, `NOT`, `BOOLAND` and `BOOLOR` write exactly
`word(0)` for false or `word(1)` for true. These results can feed arithmetic, `IF` and `VERIFY` directly.

| Assembly | Execution |
| --- | --- |
| `BOOLAND (dst:dest) (a:scalar) (b:scalar)` | Convert both inputs to booleans and return their logical AND. |
| `BOOLOR (dst:dest) (a:scalar) (b:scalar)` | Convert both inputs to booleans and return their logical OR. |
| `NOT (dst:dest) (src:scalar)` | Convert the input to a boolean and negate it. |
| `ADD (dst:dest) (a:word-source) (b:word-source)` | Return the sum as a word, wrapping modulo $2^{64}$. |
| `SUB (dst:dest) (a:word-source) (b:word-source)` | Return the difference `a − b` as a word, wrapping modulo $2^{64}$. |
| `MUL (lowDst:dest) (highDst:dest) (a:word-source) (b:word-source)` | Write both halves of `a × b`. |
| `MULADD (lowDst:dest) (highDst:dest) (a:word-source) (b:word-source) (c:word-source) (d:word-source)` | Write both halves of `a × b + c + d`. |
| `ACC (lo:reg) (hi:reg) (a:word-source) (b:word-source)` | Assembly shorthand for `MULADD lo hi a b lo hi`. |
| `NUMEQUAL (dst:dest) (a:word-source) (b:word-source)` | Return numerical equality. |
| `LT (dst:dest) (a:word-source) (b:word-source)` | Return `word(1)` if `a < b` under unsigned ordering, otherwise `word(0)`. |

For example, `SUB r0 b0 b1;` sets `r0` to $2^{64}-1$. Then
`LT r1 b0 r0;` writes `word(1)` and `LT r1 r0 b0;` writes `word(0)`.

`MULADD` computes the exact unsigned integer $t = a \times b + c + d$.
Both addends have weight one. With $M = 2^{64}-1$, the largest
possible result is $M^2 + 2M = 2^{128}-1$.

Read all sources in operand order before writing either destination.
Let $h = \lfloor t/2^{64}\rfloor$. Write `word(h)` to `highDst`,
then `word(t)` to `lowDst`. Each write follows the ordinary destination rule.
Naming the same register twice retains the low half. Two
`push(m0)` destinations leave the low half as the newest entry.

`MUL` and `ADD` have compact encodings for special cases of this
calculation. `MUL` sets both addends to zero and writes both halves.
`ADD` computes $1 \times a + b + 0$ and writes only the low half,
so `ADD push(m0) r0 r1;` pushes exactly one word.

`ACC r0 r1 r2 r3;` adds the old values of `r0` and `r1` to the
product of `r2` and `r3`. For example, `r0` can hold a partial sum
and `r1` an incoming carry. The result replaces them with the low
word and the outgoing carry, respectively.

For example, `MUL` with both inputs equal to $M$ returns high $M-1$
and low $1$. `MULADD` with all four inputs equal to $M$ returns $M$
in both halves.

#### Byte reductions

A small set of bytewise distances and products lets programs check
digit sums, ranges and differences between strings.[^reductions]

| Assembly | Execution |
| --- | --- |
| `REDUCE (mode:reduction) (dst:dest) (lhs:scalar[0..=520]) (rhs:reduction-source) (out:u8<1..=8>)` | Reduce the paired bytes as specified below and return `LE(result,out)`. |

Read `lhs` as a string of $n$ unsigned bytes, $0 \le n \le 520$.
Pair each byte $x$ with the immediate byte $y$ or with the byte $y$
at the same position in `rhs`. A scalar `rhs` must have exactly $n$
bytes, even when it contains a single byte. For example, `15` repeats
the value 15 while `b15` supplies a one-byte string.

| Mode | Code | Result over all pairs | Maximum at 520 bytes |
| --- | ---: | --- | ---: |
| `L1` | 0 | Sum of absolute differences | 132,600 |
| `L0` | 1 | Count of positions where $x \ne y$ | 520 |
| `L2SQ` | 2 | Sum of $(x-y)^2$ | 33,813,000 |
| `LINF` | 3 | Maximum absolute difference | 255 |
| `DOT` | 4 | Sum of $x \times y$ | 33,813,000 |
| `HAMMING` | 5 | Total number of set bits in the bytewise XOR | 4,160 |

Every mode returns zero for empty inputs. Compute the result exactly.
Even the largest possible sum, $520 \times 255^2 = 33{,}813{,}000$,
fits in an unsigned 32-bit integer. Execution fails if the result
does not fit the requested output width.

[^reductions]: With an immediate zero, `L1` sums bytes, `L0` counts
    nonzero bytes, `L2SQ` sums squares, `LINF` finds the maximum and
    `HAMMING` counts set bits. With 255, `LINF` gives 255 minus the
    minimum of a nonempty string. For base-16 digits, `REDUCE L1 r0 r1 15 2;`
    sums the complements for a Winternitz checksum. Use `BYTEREV r0 r0;`
    before extracting its most significant digits with `DIGITS`.
    With two strings,
    `L1` measures their sum of absolute differences, `L0` counts differing
    bytes and `HAMMING` counts differing bits. `DOT` computes a weighted
    sum, including a sum over positions selected by a zero-one mask.

#### Hashing and Merkle paths

| Assembly | Execution |
| --- | --- |
| `SHA256STREAM UPDATE (dst:dest) (state:stream-state) [FRAMED] (segments:vector)` | Absorb the serialized vector and return the continuation without padding. |
| `SHA256STREAM FINALIZE (dst:dest) (n:u8<1..=32>) (state:stream-state) [FRAMED] (segments:vector)` | Absorb the serialized vector, apply SHA-256 padding and return the first `n` digest bytes. |
| <a id="op-hash"></a>`HASH (dst:dest) (n:u8<1..=32>) (segments:vector)` | Shorthand for `SHA256STREAM FINALIZE dst n IV segments…`. An empty vector hashes the empty string. |
| `CHAIN (dst:dest) (state:initial-value) (start:chain-start) (end:u8) (widths:width-pair) (segments:vector)` | Apply an addressed hash chain as defined below. |
| `PATH (dst:dest) (prefix:scalar) (index:scalar[0..=8]) (mode:path-mode) (widths:width-pair) (node:initial-value)` | Fold an addressed binary Merkle path as defined below. |
| `PATH TAPBRANCH (dst:reg) (node:scalar__32) (region:region-id) (count:word-source)` | Consume the oldest `count` siblings of a fixed-width `u256` region and return the [TapBranch fold](register-script-introspection.md#path-tapbranch). |

Read the stream state before resolving the vector. The literal `IV`
starts a fresh SHA-256 computation. All other state sources must hold a
[serialized context](register-script-introspection.md#state-encoding)
of 40–103 bytes, including any pending partial block. An empty register
fails. Each call accepts up to 64 segments of at most 520 bytes each,
or 33,280 payload bytes plus up to 512 bytes of framing. The cumulative
byte count including framing must stay below `2^61` in both modes.
The [streaming rules](register-script-introspection.md#streaming-sha-256)
define serialization, compression and padding. Write the destination
only after reading every source. It may reuse the state register.

For double SHA256, hash the full first digest. For example,
`HASH r0 32 r1 r2; HASH r0 32 r0;` computes double SHA256 of
`r1 || r2` without storing the concatenation.

##### Addressed hashing

In assembly, write `w:n` as the address field width and digest width
in bytes, for example `4:16`. Require `1 ≤ w ≤ 8` and
`1 ≤ n ≤ 32`. Let `H(x)` be
the first `n` bytes of SHA256 of `x`.

<a id="op-chain"></a>**CHAIN.** Read the initial `n`-byte state from
a scalar or consume `n` witness bytes for `witness`, even for zero
rounds. Read `start` as an unsigned scalar of at most eight bytes or
use `rN[i]` to read one unsigned byte of register `rN` at the innermost
loop ordinal. The latter fails outside a loop or past the end of the
register. Read these sources before resolving the prefix. `end` is
an immediate unsigned byte. Require `start ≤ end ≤ 2^(8w)`. Let `P`
be the concatenation of the expanded vector and `p` its number of
segments. Require `p + 2 ≤ 64` and `len(P) + w + n ≤ 1024`, including
for a zero-round chain. For each integer `j` from `start` inclusive
to `end` exclusive set `state = H(P || BE(j,w) || state)`. Return the
final state. [WOTS+ loop example](register-script-introspection.md#chain-inputs)

<a id="op-path"></a>**Addressed PATH.** In assembly, use `node:depth` to fold an
existing node or `leaf:depth` to hash the starting value as a leaf first.
The depth is in 0–127. For the final operand, use a scalar source
or `witness` to read the starting value from the witness stream.

Read `prefix` and `index` as scalar sources. The index is
at most eight bytes and its unsigned value must fit `w` bytes. Let
`P` be the prefix bytes and `d` the depth. Read the `n`-byte
initial node from the witness stream for `witness`, or
from the indicated scalar source otherwise. Read `d` further
`n`-byte siblings from the stream in leaf-to-root order. Require
`len(P) + 2w + 2n ≤ 1024`, including for depth zero.

In `leaf` mode, first replace the node with
`H(P || BE(0,w) || BE(index,w) || node)`. Then for heights `h` from
1 through `d`, place the current node on the left if the low bit of the
current index is zero, or on the right otherwise. Place the next sibling
on the other side. Shift the index right by one bit and replace the node
with `H(P || BE(h,w) || BE(index,w) || left || right)`. Return the final
node. The index may retain high bits above the folded levels. This makes
the parent address usable in an enclosing tree.

**PATH TAPBRANCH.** Read the starting node and count before consuming
siblings. Require `count ≤ 128` and at least that many live entries.
At each level, take the oldest remaining entry, sort it and the current
node lexicographically, and compute their tagged `TapBranch` hash in that
order. A count of zero copies the node. The region may come from
`LOADPATH` or from ordinary writes. [Subtree replacement example](register-script-introspection.md#replacing-an-authenticated-subtree)

#### Transaction fields

| Assembly | Execution |
| --- | --- |
| `TXGET (dst:dest) (field:tx-field) [(index:word-source)]` | Read the selected [transaction field](register-script-introspection.md#indexed-transaction-fields). The field determines whether an index is required. |

Use the same transaction and spent outputs as for `SIGHASH`. Indices
start at zero. An out-of-range index or a selected script longer than
520 bytes fails execution. The [field table](register-script-introspection.md#indexed-transaction-fields)
defines the indices and result bytes. For `INPUT_LEAFHASH` and
`LOADPATH`, use the [authenticated script path](register-script-introspection.md#authenticated-script-paths)
of the selected input, including when it is another input. A spend
without an authenticated path fails either read. Use [`TIMELOCK`](#timelocks)
for threshold checks. Comparing the exact sequence or locktime field
can impose stronger constraints on the spending transaction.

`SPENDING_TOTAL` sums the values of the previous outputs spent by all
inputs. `TX_FEE` subtracts the sum of all new output values from that
total. Both [transaction totals](register-script-introspection.md#transaction-totals)
are unindexed and cost one tick each. They include inputs verified
under other script rules and are independent of the signature hash type.

#### Transaction signatures

| Assembly | Execution |
| --- | --- |
| <a id="op-sighash"></a>`SIGHASH (dst:dest) (type:hash-type)` | Return the 32-byte transaction signature digest for the selected hash type. |
| `LOADCURVE (curve:curve-name)` | Select the named curve. |
| `LOADCURVE EXPLICIT (p:curve-field) (a:curve-field) (b:curve-field) (Gx:curve-field) (Gy:curve-field) (n:curve-field)` | Install six explicit parameters in `C`. Each assembly parameter is a hex literal and all six have the same byte width. |
| `BIP340SCHNORRVERIFY (expected:expectation) (key:scalar__w) (signature:scalar__2w) (message:scalar__32)` | Require the x-only Schnorr verdict on `C` over the supplied 32-byte message to match `expected`. |

In these signatures, `w` is the selected curve’s coordinate width in
bytes. The companion curve BIP specifies the supported domains and
signature algorithm for `LOADCURVE` and `BIP340SCHNORRVERIFY`.
[Curve instructions](register-curves.md#specification)

`SIGHASH` accepts a hash type by name, by number or from a register.
The names are `DEFAULT`, `ALL`, `NONE` and `SINGLE`. The last three
also accept the suffix `|ANYONECANPAY`. A number must be an
[assigned hash type](#signatures-and-timelock-layouts) in decimal or
hexadecimal. For example, `SIGHASH r2 0x01;` and `SIGHASH r2 ALL;`
encode identically.

For a register source, require exactly one byte containing an assigned
hash type. Read it before writing the destination, even when both
operands name the same register. A program that accepts a
witness-supplied type must enforce any restrictions it needs on the
transaction fields covered by the signature.

All three forms accept a final `|CODEPOSITION` suffix. The vertical bar
is literal, as in `SIGHASH r2 ALL|CODEPOSITION;`. Without the suffix,
`site` is `0xffffffff`. With it, `site` is the zero-based byte offset of this
`SIGHASH` header from the start of the complete decoded program, including
the directory and routine definitions. Use the same offset on every loop
iteration and every invocation of a routine, including through `BATCH`.
The suffix applies only to this instruction. Only the resolved hash type
enters the BIP 341 signature message. Compute the digest as follows.

```text
TaggedHash("TapSighash", 00 || SigMsg(type, 1) || tapleaf_hash || 00 || LE32(site))
```

The leaf fixes the signature epoch at zero, `ext_flag` at one and
the key version at zero. Neither operand can override these values.
`LE32` encodes four little-endian bytes, and `SigMsg` is the BIP 341 common
signature message for the spending transaction, spent outputs, current
input and optional annex. If present, the annex commitment includes its
CompactSize length.
A SINGLE type without a corresponding output fails. Validators may cache digests
by input, site and hash type.
[BIP 341](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki)

For example, two distinct `SIGHASH r3 DEFAULT|CODEPOSITION` instructions
in one program commit to different offsets. A single instruction shared
by two branches commits to the same offset on either path. See
[Separating signature messages](#separating-signature-messages) for a routine that distinguishes its callers.

To authorize a transaction with a Schnorr signature, supply the digest
as the last operand of `BIP340SCHNORRVERIFY` and use the literal `1` as
the first operand. Use `LOADCURVE secp256k1;` to select that curve.
Multiple signature checks can use the same digest.

The expectation is a literal `1` (valid), a literal `0` (invalid), or
a register from `r0` through `r13`. A register must already hold exactly
`word(1)` or `word(0)`. The instruction writes no result. A mismatch
or an incorrect operand length fails the input. If the signature service
cannot complete the check, abort validation without a consensus verdict.
A service failure can never satisfy an expectation of `0`. Handle an
absent signature before executing the check.

A fraud proof can require a well-framed invalid signature with `0`.
For example, Alice signs a claim that Bob's signature is valid, committing
to Bob's key, message and exact signature bytes. Check Alice's signature
with `1` and Bob's with `0`. Any well-framed failing signature meets the
negative expectation. Without a commitment to its bytes, a third party
could substitute another invalid signature and change the wtxid.
[Curve verification](register-curves.md#signature-verification) ·
[Signed secp256k1 example](web/wasm/policy_samples.py)

#### Timelocks

Each assigned `TIMELOCK` mode takes one scalar source, `amount`. Decode
`amount` as a minimally encoded nonnegative Script number of at most five
bytes. Let `L` be the spending transaction's `nLockTime` and `S` the
executing input's `nSequence`, both unsigned 32-bit integers.

| Assembly | Execution |
| --- | --- |
| `TIMELOCK ABS_HEIGHT (amount:scalar[0..=5])` | `amount ≤ L < 500000000` (block height) |
| `TIMELOCK REL_BLOCKS (amount:scalar[0..=5])` | Bit 22 of `S` is clear and `amount ≤ (S & 0xffff)` (blocks) |
| `TIMELOCK ABS_TIME (amount:scalar[0..=5])` | `500000000 ≤ amount ≤ L` (Unix timestamp in seconds) |
| `TIMELOCK REL_TIME512 (amount:scalar[0..=5])` | Bit 22 of `S` is set and `amount ≤ (S & 0xffff)` (512-second intervals) |

Both absolute modes require `S ≠ 0xffffffff`. Both relative modes require
transaction version ≥ 2, interpreted as an unsigned 32-bit integer,
and bit 31 of `S` clear. The relative amount is a count in the range
0 through 65,535. Only bits 31, 22 and 0 through 15 of `S` participate
in a relative check. These requirements also apply when the count is zero.

The host enforces transaction finality and sequence locks. For example,
`CONST r0 0xa0bb0d; TIMELOCK ABS_HEIGHT r0;` checks a minimum lock
time of 900,000. A transaction with that lock time can first be mined
at height 900,001. Absolute time locks use the median
time past of the block preceding the candidate block. Relative time
locks measure from the median time past of the block preceding the spent
output's confirmation to that of the block preceding the candidate block.
[BIP 65](https://github.com/bitcoin/bips/blob/master/bip-0065.mediawiki) · [BIP 68](https://github.com/bitcoin/bips/blob/master/bip-0068.mediawiki) ·
[BIP 113](https://github.com/bitcoin/bips/blob/master/bip-0113.mediawiki)

### Encoding and operands

This section gives the witness framing, the program directory, and
the bytes for every instruction. For example, `CONST r3 0xdeadbeef;`
encodes as `23 04 de ad be ef`.

| Bytes | Meaning |
| --- | --- |
| `23` | The high four bits select the `CONST` family. The low four bits select register `r3`. |
| `04` | The CompactSize length of the four-byte literal. |
| `de ad be ef` | The literal bytes stored in `r3`. |

In a wire layout such as `20+dst`, the entire expression is one byte.
Add the destination number to hexadecimal `20`. A destination
(`dst`) is `r0` through `r14` or `push(m0)`. The registers encode as
`0` through `e`, and `push(m0)` encodes as `f`. A field restricted to
a register, such as `lhs` in `VERIFY_EQUAL`, accepts only `0` through
`e`. Many families encode the whole opcode in the high four bits.
Family `b` uses a second byte to select the operation. In family
`5`, the whole first byte selects the instruction.
See [why instructions share headers](#instruction-and-witness-layout).

Wire layouts list fields in byte order. Literal bytes are hexadecimal.
For example, `MOVE r0 b0;` encodes as `60 01 10`. The first byte
`60` selects `JOIN` and destination `r0`. The count is one. The last byte
`10` selects the assembly constant `b0`, whose value is one zero byte.
Numbers in formulas are decimal unless prefixed with `0x`.

A field occupies one byte unless its encoding specifies otherwise.
Brackets mark a field that is present only under the stated condition,
such as `[q]` in `SHA256STREAM`. The notation `BE(x,n)` specifies exactly `n`
big-endian bytes. `ULEB128(x)` encodes an unsigned 32-bit integer in
shortest-form LEB128. CompactSize also uses its shortest encoding.

The body length for a structured instruction counts the encoded bytes
in that body. Operands and nested code ranges must fit inside the
enclosing program or body.

#### Witness and leaf framing

The provisional leaf version for Register Script is `0xda`.

BIP 360 version 0.13.0 executes depth-zero leaves. At every path depth,
check the selected leaf against the spent output and apply the rules for
its leaf version. At depth zero, the output root is the TapLeaf hash.
[BIP 360 depth-zero execution](https://github.com/bitcoin/bips/pull/2388)

The witness for a register leaf contains these items in order.

1. The **witness stream** holds the bytes the program will read.
2. The **program** holds the code the output commits to. The TapLeaf
   hash covers the leaf version, the CompactSize length, and those bytes.
3. The **control block** begins with the leaf version OR 1 and contains
   zero through 128 sibling hashes of 32 bytes each. At depth zero, it
   is the single byte `db`.
4. An optional **annex** follows the control block.

After annex removal, require exactly three items. Encode an empty
stream with a zero length byte. The entire serialized input witness
is limited to 4,000,000 bytes, including the item count and every
element length prefix.

With an empty stream and an empty program at depth zero, the complete
witness is `03 00 01 00 01 db`.

#### Program directory

Bit 7 of the first byte indicates an explicit compute allowance.
When set, read the allowance in 0–4,000,000 CU immediately after
that byte. When clear, calculate the default from the physical witness
size. Admission can read this field before parsing the declarations.

Let `h` be the low seven bits of the first byte. They encode the two
counts as follows. The region count includes only explicit descriptors.
A region count of zero selects the default layout and omits all
region descriptors.

| Value of `h` (decimal) | Region count | Routine count |
| --- | --- | --- |
| 0–62 | `h & 7` | `h >> 3` |
| 63–127 | `h − 63` | Read one byte after the optional allowance. |

Require the first form whenever both counts are below eight, except
when both equal seven. For example, one region and one routine give
`09`. Seven of each give `46 07` with the default allowance.
Reject a longer encoding of a pair that fits the first form.

```text
header
if header & 128: ULEB128(allowance_CU)
if (header & 127) >= 63: routine_count
(ULEB128(width_code), ULEB128(slot_count)) × region_count
routine_descriptor × routine_count
raw bodies in directory order
main instruction bytes through end of program
```

The counts allow 0–64 region descriptors and 0–255 routines. IDs
start at zero and follow directory order. Each slot count and the
first routine size, if present, must be positive.

##### Routine descriptors

Each routine descriptor starts with `ULEB128(16 × body_size + tag)`.
The upper bits give the stored body size in bytes. The low four bits
select the rest of the descriptor.

| Tag | Following fields | Meaning |
| --- | --- | --- |
| 0–14 | None | Arity equals the tag. No return registers. |
| 15 | One byte `16 × count + arity` | Arity is 0–15. Decode the return set from `count` below. |

For `count` in 0–14, return the first `count` registers starting at
`r0`. A count of zero requires arity 15, since all smaller arities
with no returns use the short form. For `count = 15`, read a two-byte
little-endian mask. Bit `i` selects register number `i`, with bit zero
selecting `r0`. Reject a set bit 15 or a mask equal to `(1 << n) − 1`
for any `n` in 0–14. Returning all fifteen registers uses `ff 7f`.

For example, a four-byte body taking two arguments has descriptor
`42` with `RETURNS ()`, `4f 22` with `RETURNS (r0, r1)`, and
`4f f2 05 00` with `RETURNS (r0, r2)`.

Read all descriptors before the first body. The sum of the sizes
must fit the remaining bytes. Each positive size consumes the next
contiguous body. A zero size makes this ID an alias of the preceding
ID, reusing its body range and scan summary. Consecutive aliases share
one body. Each ID retains its own arity and return set. Main occupies
the remaining bytes and may be empty. The empty program encodes as `00`.

##### Memory descriptors

| Assembly | Base width code | Range |
| --- | --- | ---: |
| `EMPTY uN mI[cap];` | `N/8` | 1–520 |
| `EMPTY bytesW* mI[cap];` | `520 + W` | 521–1040 |
| `FILL(0) uN mI[cap];` | `2048 + N/8` | 2049–2568 |
| `FILL(z"") bytesW* mI[cap];` | `2568 + W` | 2569–3088 |

For a region declaring `k` cursors, encode
`width_code = base_width_code + 4096 × k`. The low twelve bits must
match a base code in the table. The remaining bits give `k`.
Reject more than 255 cursors in total. For example,
`FILL(0) u8 m0[3] CURSORS(c0, c1);` encodes its descriptor as
`81 50 03` (width code 10,241 and three slots). Regions without
cursors use the base code directly.

Encode `cap` as the slot count. The
[memory region and routine example](#shared-code) encodes as follows.

```text
09 01 02  20  b0 50               # one region, two-byte body, arity zero
60 01 11  5c 00                   # r0 = 01, call
60 01 12  5c 00                   # r0 = 02, call
60 01 13  5c 00                   # r0 = 03, call
b1 80  c1 81 02                   # pop front, verify r1 == 02
```

#### Scalar and vector operands

In the instruction layouts, `scalar(x)` is the one-byte selector
for assembly operand `x`. Unassigned scalar selectors fail on
execution.

| Assembly | Selector | Value |
| --- | --- | --- |
| `r0` through `r14` | `00–0e` | Contents of the named register |
| `b0` through `b15` | `10–1f` | One byte with value 0 through 15 |
| `z""` | `20` | Empty string |
| `z256` | `21` | 256 zero bytes |
| `z2` through `z8` | `22–28` | 2 through 8 zero bytes, respectively |
| `z12`, `z16`, `z24`, `z32` | `29–2c` | 12, 16, 24 or 32 zero bytes, respectively |
| `z48`, `z64`, `z128` | `2d–2f` | 48, 64 or 128 zero bytes, respectively |
| `i` | `30` | Innermost active loop ordinal as one unsigned byte |
| `mN[age]`, `mN[i]`, or `mN[oldest+i]` | `40–7f` | Indexed value from memory region 0–7, with constant ages 0–5. See [Memory instructions and operands](#memory-instructions-and-operands). |

For memory selectors, `region = (selector − 0x40) div 8` and
`mode = selector mod 8`. Modes 0–5 name the corresponding
constant age, mode 6 names age `i`, and mode 7 names age
`count − 1 − i`.

A vector contains `q` selector bytes. In `CHAIN`, state tags `80–ef`
encode `q` in the tag. All other tags use a separate count byte before
the selectors. For `JOIN`, set bit 7 of the count byte for `FRAMED`
and clear it otherwise. Its low seven bits give `q`.
[`SHA256STREAM`](#byte-strings-arithmetic-and-hashing)
packs small counts with the digest width or mode code.
Scalar selectors contribute one segment.
Selectors `80–bf` encode `pop(m0):1` through `pop(m0):64`,
respectively. On execution both `q` and the number of expanded
segments must be in 0–64.

<a id="bank-routine-and-batch-layouts"></a>

#### Memory, routine, and batch layouts

The register number is in the low four bits of the first byte.
Short forms add a region number in 0–15 to the base operation
byte. In extended forms the low six bits of the region byte select
the region. For operation `a2`, bit 6 selects the front when set
and the back when clear. Any other high bit set in an extended
region byte fails on execution. For a cursor access the scan already
requires the entire region byte to equal the cursor’s region ID.

| Assembly | Short wire layout | Extended wire layout |
| --- | --- | --- |
| `BREAD (dst:reg) (region:region-id) (age:entry-age)` | `b0+dst 40+region age` | `b0+dst a0 region age` |
| `WRITE (region:region-id) (src:reg)` | `b0+src 50+region` | `b0+src a1 region` |
| `PUSH (region:region-id) (src:reg)` | `b0+src 60+region` | `b0+src a2 region` |
| `PUSHFRONT (region:region-id) (src:reg)` | — | `b0+src a2 40+region` |
| `POP (dst:reg) (region:region-id)` | `b0+dst 70+region` | `b0+dst a3 region` |
| `POPFRONT (dst:reg) (region:region-id)` | `b0+dst 80+region` | `b0+dst a4 region` |
| `COUNT (dst:reg) (region:region-id)` | `b0+dst 90+region` | `b0+dst a5 region` |
| `BWRITE (region:region-id) (age:entry-age) (src:reg)` | — | `b0+src a6 region age` |

The following operations have a single layout. The region number
occupies bits 0–5 in each. For `TRIM`, bit 7 selects `ALL` and bit 6
must be zero. The scanner uses bit 7 to determine the instruction
length. Check the region and reserved bits during execution.

| Assembly | Wire layout |
| --- | --- |
| `TRIM (region:region-id) (front:word-source) (back:word-source)` | `5f region scalar(front) scalar(back)` |
| `TRIM (region:region-id) ALL` | `5f 80+region` |
| `LOADPATH (region:region-id) (input:word-source)` | `cf region scalar(input)` |

The first age byte selects the wire layout. Unassigned age bytes
fail on execution.

| Assembly age | Wire field | Zero-based age |
| --- | --- | --- |
| `n` for 0–63 | `00–3f` | The immediate byte |
| `i` or `i+n` | `40–7f` | `(byte − 0x40) + i` |
| `n-i` | `80–bf` | `(byte − 0x80) − i` |
| `r0` through `r14` | `c0–ce` | Unsigned eight-byte word in register `byte − 0xc0` |
| `2i` or `2i+n` | `d0–ef` | `(byte − 0xd0) + 2i` |
| `n` for 64–2,111 | `f0–f7` then one byte `x` | `64 + (byte − 0xf0) + 8 × x` |
| Cursor operand | `f8 ULEB128(selector) ULEB128(argument)` | Resolve the nonzero cursor selector as for a call argument below. |
| `n` above 2,111, or `long:n` | `ff ULEB128(n)` | The immediate age `n` |

For example, ages 64, 71, 72 and 2,111 encode as `f0 00`, `f7 00`,
`f0 01` and `f7 ff`. These bytes are operands of `BREAD` or `BWRITE`.

##### Calls and batches

| Assembly | Wire layout |
| --- | --- |
| `CALL fN EXEC CLOBBER;` | `5c N` |
| `CALL fN ARGS … CLOBBER;` | `5c N arguments` |
| `CALL fN EXEC RESTORE;` | `5e N` |
| `CALL fN ARGS … RESTORE;` | `5e N arguments` |
| `BATCH { … }` | `5d record … ff` |

A record consists of the one-byte routine ID `N` and exactly as many
arguments as its directory entry specifies. Arity zero selects `EXEC`
and consumes no argument bytes. A positive arity selects `ARGS`.
Standalone calls prefix the record with `5c` or `5e`.

A batch contains one or more consecutive `CLOBBER` records, each
omitting the `5c` prefix. Read `ff` as the terminator only where the
next ID would begin. For example, if `f0` has arity zero and `f1` has
arity one, `5d 00 01 00 01 ff 00 ff` calls `f0`, passes the literal
`0xff` to `f1`, then calls `f0` again.

Each argument starts with `ULEB128(selector) ULEB128(argument)`.

| Selector | Operand |
| --- | --- |
| 0 | Literal. Read `argument` more bytes, with length in 0–520. Only valid as a call argument. |
| `2 × id + 1` | Relative cursor access. Decode `argument` as a zigzag delta. Even `n` means `n / 2` and odd `n` means `−(n + 1) / 2`. Zero reuses the current age. |
| `2 × id + 2` | Absolute cursor access. Set cursor `id` to age `argument`. |

For example, `c0`, `c0+=1`, `c0-=1` and `c0=0` encode as
`01 00`, `01 02`, `01 01` and `02 00`, respectively. The same
pairs follow the age byte `f8` in memory instructions.

#### Instruction byte layouts

The table encodes the remaining instructions. A term such as
`b0+dst` fills the low four bits with the destination. An operand
such as `count` without a separate encoding occupies one unsigned
byte.

##### Constants, witness reads, and control

| Assembly | Wire layout |
| --- | --- |
| `CONST (dst:dest) (data:hex) [AS (name:label)]` | `20+dst CompactSize(len(data)) data` |
| `SPECSTR (dst:dest) (id:string-id)` | `d0+dst 30+tag` |
| `READ (dst:dest) (count:u8<1..=255>)` | `00+dst count` |
| `ARG (dst:dest)` | `b0+dst 01` |
| `LOAD32 (dst:dest)` | `b0+dst 2a` |
| `LOADCOMPACT (dst:dest)` | `b0+dst 2b` |
| `PACKCOMPACT (dst:dest) (src:scalar__8)` | `d0+dst b0+s [scalar(src)]` |
| `UNPACK (dst:dest) (src:scalar) (format:word-format)` | `d0+dst 80+16×format+s [scalar(src)]` |
| `PACK (dst:dest) (src:scalar__8) (format:word-format)` | `d0+dst 50+16×format+s [scalar(src)]` |
| `IF (condition:word-source) { … } [ELSE { … }]` | `53 scalar(condition) CompactSize(t) CompactSize(f) true_body false_body` |
| `REPEAT(0..=(last:u8)) { … }` | `50 last length body` |
| `VERIFY (src:scalar)` | `52 scalar(src)` |
| `MOVE (dst:dest) (src:scalar)` | `60+dst 01 scalar(src)` |

For `CONST`, encode the literal byte count as a shortest-form CompactSize.
No length that fits in a program requires the prefix `ff`. The pair
`20+dst ff` is a structural `SUCCESS` marker.

###### Unary operations and field reads

The high nibble of the second byte in family `d` selects one of
sixteen modes. Modes 0–2 encode [signature hashes](#signatures-and-timelock-layouts).
Mode 3 loads a named string. The low nibble is the ID for 0–6 and
the ID minus eight for 16–22. For example, `db 30` loads the
`TapLeaf` digest into `r11`. Mode 4 selects a transaction field.
The low nibble is the field number. Only fields 6–12 have an index byte.

Modes 5–7 encode `PACK` and 8–10 encode `UNPACK`. In each group,
`format` is 0 for `scriptnum`, 1 for `ule` and 2 for `ube`. The last
five modes encode `PACKCOMPACT`, `BYTEREV`, `INVERT`, `SIZE` and
`NOT` in order. For modes 5–15 use `s` equal to the source register
number. For all other sources set `s` to 15 and append the scalar
selector. A missing extension byte fails the scan. An extended
register selector fails on execution. Only `SIZE` accepts the
extended byte `0f` for `PROGRAM`.

In an `IF`, `t` and `f` count the true and false body bytes.
An omitted `ELSE` has length zero. In `REPEAT`, `last` and
`length` are single bytes. The body occupies exactly `length`
bytes. A zero length fails when the loop executes.

##### Byte strings, arithmetic, and hashing

| Assembly | Wire layout |
| --- | --- |
| `SIZE (dst:dest) (src:scalar)` | `d0+dst e0+s [scalar(src)]` |
| `SIZE (dst:dest) PROGRAM` | `d0+dst ef 0f` |
| `JOIN (dst:dest) [FRAMED] (segments:vector)` | `60+dst count_with_framing selectors` |
| `SLICE (unit:slice-unit) (dst:dest) (src:slice-source) (start:u8) (length:u8) [PAD (out:u8<1..=255>)]` | `30+dst flags tail`, `30+dst flags start length` or `b0+dst 00 flags start length out` |
| `SLICE (unit:byte-unit) (dst:dest) PROGRAM (start:program-offset) (length:program-length)` | `30+dst flags start length` or `b0+dst op BE(fields,4)` |
| `JOIN_BITS (dst:dest) (high:scalar[0..=8]) (low:scalar[0..=8]) (shift:u8<0..=64>) (out:u8<1..=8>)` | `40+dst high_w low_w shift_w` |
| `DIGITS (dst:dest) (src:scalar) (offset:u8) (width:u8<1..=8>) (count:u8<1..=64>)` | `90+dst BE(fields,2) [offset]` |
| `BYTEREV (dst:dest) (src:scalar)` | `d0+dst c0+s [scalar(src)]` |
| `XOR (dst:dest) (a:scalar) (b:scalar)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `AND (dst:dest) (a:scalar) (b:scalar)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `OR (dst:dest) (a:scalar) (b:scalar)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `INVERT (dst:dest) (src:scalar)` | `d0+dst d0+s [scalar(src)]` |
| `EQUAL (dst:dest) (a:scalar) (b:scalar)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `VERIFY_EQUAL (lhs:reg) (rhs:equality-source)` | `c0+lhs tag [length] [literal]` |
| `BOOLAND (dst:dest) (a:scalar) (b:scalar)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `BOOLOR (dst:dest) (a:scalar) (b:scalar)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `NOT (dst:dest) (src:scalar)` | `d0+dst f0+s [scalar(src)]` |
| `ADD (dst:dest) (a:word-source) (b:word-source)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `SUB (dst:dest) (a:word-source) (b:word-source)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `MUL (lowDst:dest) (highDst:dest) (a:word-source) (b:word-source)` | `b0+lowDst b0+highDst scalar(a) scalar(b)` |
| `MULADD (lowDst:dest) (highDst:dest) (a:word-source) (b:word-source) (c:word-source) (d:word-source)` | `b0+lowDst 0c highDst scalar(a) scalar(b) scalar(c) scalar(d)` |
| `NUMEQUAL (dst:dest) (a:word-source) (b:word-source)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `LT (dst:dest) (a:word-source) (b:word-source)` | `80+dst x y` ([grouped ALU](#grouped-alu)) |
| `REDUCE (mode:reduction) (dst:dest) (lhs:scalar[0..=520]) (rhs:reduction-source) (out:u8<1..=8>)` | `a0+dst lhs_tag rhs [mode_width]` |
| `SHA256STREAM UPDATE (dst:dest) (state:stream-state) [FRAMED] (segments:vector)` | `10+dst 00 code state_with_mode [q] selectors` |
| `SHA256STREAM FINALIZE (dst:dest) (n:u8<1..=32>) (state:stream-state) [FRAMED] (segments:vector)` | `10+dst width_count [code [state_with_mode [q]]] selectors` |
| `HASH (dst:dest) (n:u8<1..=32>) (segments:vector)` | Raw `SHA256STREAM FINALIZE` from `IV` |
| `CHAIN (dst:dest) (state:initial-value) (start:chain-start) (end:u8) (widths:width-pair) (segments:vector)` | `e0+dst state_tag start end widths [q] selectors` |
| `PATH (dst:dest) (prefix:scalar) (index:scalar[0..=8]) (mode:path-mode) (widths:width-pair) (node:initial-value)` | `70+dst prefix_tag index_tag mode widths [node]` |
| `PATH TAPBRANCH (dst:reg) (node:scalar__32) (region:region-id) (count:word-source)` | `b0+dst 32 scalar(node) region scalar(count)` |
| `TXGET (dst:dest) (field:tx-field) [(index:word-source)]` | `d0+dst 40+field [scalar(index)]` |

###### Grouped ALU

Family `8` encodes ten binary operations. The low nibble selects the
destination. Read both bytes `x y` before checking for a marker.
The slot is `32 × (x >> 3) + (y >> 3)`. Slots 996 through 1,023
are structural `SUCCESS` markers. Every other slot selects a mode
and two groups of eight scalar selectors.

| Mode (decimal) | Operations in mode order | Groups for each operand |
| --- | --- | --- |
| 0–3 | `ADD`, `SUB`, `NUMEQUAL`, `LT` | 0–3, 8–15 |
| 4–7 | `AND`, `OR`, `XOR`, `EQUAL` | 0–5, 8–15 |
| 8–9 | `BOOLAND`, `BOOLOR` | 0–2, 8–15 |

Construct the slot assignments as follows, using decimal numbers.

1. Visit triples `(mode, left, right)` in lexicographic order, using
   the groups in the table. Skip `left > right` except for `SUB` and
   `LT`. Within one group, both operand orders remain valid.
2. When both groups are below 4, assign the triple to
   `32 × (4 × floor(mode / 4) + left) + 4 × (mode mod 4) + right`.
   Save the other triples in visitation order.
3. Assign the saved triples in order to the remaining slots in
   increasing order, starting with the lowest unused slot.

The operand tags are `8 × left + (x mod 8)` and
`8 × right + (y mod 8)`. Interpret each as a scalar selector with
one change. Tag `0f` selects the loop ordinal `i`. In modes 8 and 9,
tags `12–17` fail on execution only. For example, `8f 01 02` adds
`r1` and `r2` and pushes the result to `m0`.

To assemble an instruction, use tag `0f` for `i`. Replace zero strings
by `b0` in word and Boolean operations. For Boolean operations replace
nonzero byte literals by `b1`. Keep all literal widths for modes 4–7.
For symmetric operations, swap the selectors if the left group is
larger. Look up the triple, then combine its row and column with the
low three bits of the respective selectors. The
[table generator](demo/register_alu.py) implements both directions.

###### Other field layouts

For `JOIN_BITS`, the low seven bits of each field encode, in order,
the two scalar selectors and the shift (0–64). Their high bits give
bits 0, 1 and 2 of `out − 1`, respectively.

For `REDUCE L1` with a literal right side in 0–31, set bit 7 of
`lhs_tag` and use its low seven bits for the left scalar selector.
The next byte is `8 × literal + out − 1`. Omit `mode_width`.
For example, `REDUCE L1 r0 r12 15 2;` encodes as `a0 8c 79`.

Otherwise `lhs_tag` is the left scalar selector. Bit 7 of `mode_width`
is zero for a literal `rhs` byte and one for `scalar(rhs)`. Bits 6–3
give the reduction code and bits 2–0 give `out − 1`. For example,
`REDUCE DOT r0 r1 r2 8;` encodes as `a0 01 02 a7`. Using four bytes
when the three-byte form applies fails on execution.

For `SLICE` with `PROGRAM`, select the encoding by the two immediates
before applying any loop ordinal.

| Unit | Four bytes, `flags` | Six bytes, `op` |
| --- | --- | --- |
| `bytes` | `8f` | `16` |
| `bytes[i]` | `cf` | `17` |

Use four bytes exactly when both `start` and `length` fit in one
byte each. In the six-byte form, set `fields = (start << 10) + length`.
The high 22 bits hold `start` and the low 10 bits hold `length`.
The scan checks the form. Execution checks the length and source
bounds. For example, `SLICE BYTES r0 PROGRAM 256 520;` encodes as
`b0 16 00 04 02 08`.

For scalar `SLICE`, bit 7 of `flags` selects byte units when set and
bit units when clear. Bit 6 selects indexed units when set. The
default output width is `length` in byte mode and
`max(1, ceil(length / 8))` in bit mode.

* In the four-byte form, bits 0–3 select a register in 0–14. Bits
  5–4 select the output width. Codes 0, 1, 2 and 3 select the
  default, two, four and eight bytes, respectively. Use code 0
  whenever the width equals the default.
* In the six-byte form, bits 0–5 hold the scalar selector and
  `out` gives the output width. Use this form for other register
  widths and for every other scalar source.

* In the three-byte form, the low nibble of `flags` is `f`. The high
  nibble of `tail` gives the source register, from 0 through 14.
  Let `v = (flags & 240) + (tail & 15)`. The following table uses
  hexadecimal ranges. Use this form whenever it applies.

| Value of `v` | Unit | Start | Length | Output bytes |
| --- | --- | ---: | ---: | ---: |
| `00–3f` | `bits` | `v` | 1 | 8 |
| `42–78` | `bits` | 0 | `v − 0x40` | 8 |
| `90–bf` | `bits[i]` | 0 | `v − 0x90 + 1` | Default |
| `d0–ff` | `bytes[i]` | 0 | `v − 0xd0 + 1` | Default |

Flags `8f` and `cf` select the four-byte `PROGRAM` forms. Invalid short
fields and a four-byte register slice that fits in three bytes fail
on execution. A zero-length scalar byte slice needs an explicit positive
width to succeed.

For `DIGITS`, the high seven bits of the big-endian field give a
selector. For a register at bit offset zero, use `0x31 + register`
and omit the offset. Otherwise use the scalar selector and append
the offset byte. An explicit zero offset for a register fails on
execution. The remaining fields encode count and width.

```text
selector = fields >> 9
count    = 1 + ((fields >> 3) & 63)
width    = 1 + (fields & 7)
```

For `VERIFY_EQUAL`, read one `tag` byte. With `00–7f`, use the tag
as a scalar selector and read no further bytes. With `80–fe`, read
exactly `tag − 0x80` literal bytes. With `ff`, read a one-byte
length in 127–255 and then that many literal bytes. For example,
`c1 a0` introduces a 32-byte literal compared with `r1`.

For `SHA256STREAM`, set the low five bits of `width_count` to `n − 1`
for finalization and zero for an update. Nonzero high three bits give
`q` directly and select raw finalization from the IV. Otherwise read
`code` and any state and count bytes according to the
[stream layout table](register-script-introspection.md#instruction-layout).
Exactly `q` selector bytes follow. Use the packed form for `HASH` with
1–7 selectors. For example, `HASH r1 32 r0;` encodes as `11 3f 00`
and `HASH r1 32;` as `11 1f 00`.

For `TXGET`, field codes `00–05` and `0d–0e` have no index. Codes `06–0c` take one
selector for the index. See the [field table](register-script-introspection.md#indexed-transaction-fields).
For `PATH TAPBRANCH`, the region byte gives the region ID in 0–63.

For `MUL`, the low nibbles of the first and second bytes select
the low and high destinations, respectively. For example,
`MUL r2 r3 r0 r1;` encodes as `b2 b3 00 01`.

For `MULADD`, the third byte gives `highDst`. Values outside `00–0f`
fail on execution. `ACC r0 r1 r2 r3;` expands to
`MULADD r0 r1 r2 r3 r0 r1;` and encodes as `b0 0c 01 02 03 00 01`.

For `CHAIN` and addressed `PATH`, the packed `widths` byte gives the byte
widths `w = 1 + (widths >> 5)` and `n = 1 + (widths & 31)`.
Use the shorter forms below whenever possible. A longer form that
can be shortened fails on execution.

* In `CHAIN` with 0–6 prefix selectors and a register or witness state,
  use `state_tag = 0x80 + 16 × q + state`. The low nibble is the register
  number, or 15 for `witness`. Omit the separate count. Otherwise encode
  the scalar selector or `ff` for `witness` and include the count byte
  after `widths`. Only tags `80–ef` omit the count. The start byte
  uses a scalar selector, or `31–3f` for `r0[i]` through `r14[i]`.
* In addressed `PATH` with a register index and a register or witness
  node, set bit 7 of the prefix selector. Pack the index register in
  the high nibble of `index_tag` and the node register or 15 for
  `witness` in its low nibble. Omit the final node byte. An index of
  15 fails on execution. Otherwise encode both selectors directly
  and append the node selector or `ff` for `witness`. In both forms
  the low seven bits of `mode` give the depth. Bit 7 selects `leaf`
  when set and `node` when clear.

##### Signatures and timelock layouts

| Assembly | Wire layout |
| --- | --- |
| `SIGHASH (dst:dest) (type:hash-type)` | `d0+dst type` |
| `LOADCURVE (curve:curve-name)` | `55 00 CompactSize(id)` |
| `LOADCURVE EXPLICIT (p:curve-field) (a:curve-field) (b:curve-field) (Gx:curve-field) (Gy:curve-field) (n:curve-field)` | `55 width p a b Gx Gy n` |
| `BIP340SCHNORRVERIFY (expected:expectation) (key:scalar__w) (signature:scalar__2w) (message:scalar__32)` | `54 16×expected+key 16×signature+message` or `b0+expected 24 scalar(key) scalar(signature) scalar(message)` |
| `TIMELOCK ABS_HEIGHT (amount:scalar[0..=5])` | `56 scalar(amount)` |
| `TIMELOCK REL_BLOCKS (amount:scalar[0..=5])` | `57 scalar(amount)` |
| `TIMELOCK ABS_TIME (amount:scalar[0..=5])` | `58 scalar(amount)` |
| `TIMELOCK REL_TIME512 (amount:scalar[0..=5])` | `59 scalar(amount)` |

In family `d`, a second byte below `10` selects a literal signature
hash type. Bits 0–1 encode `DEFAULT`, `ALL`, `NONE` or `SINGLE` in that
order. Bit 2 selects `ANYONECANPAY` and bit 3 selects `CODEPOSITION`.
Combining `DEFAULT` and `ANYONECANPAY` fails on execution.
Bytes `10–1e` select registers `r0` through `r14`. Bytes `20–2e`
select the same registers with `CODEPOSITION`. The register supplies
the actual hash type, including the ordinary `0x80` bit for
`ANYONECANPAY`. Tags `1f` and `2f` fail on execution. For example,
`d2 09` encodes `SIGHASH r2 ALL|CODEPOSITION;` and `d2 22` encodes
`SIGHASH r2 r2|CODEPOSITION;`.

`LOADCURVE secp256k1` selects ID 0, and `LOADCURVE P-521` selects
ID 1. Encode a named curve with a zero width and its CompactSize ID.

For `LOADCURVE EXPLICIT`, `width` is the byte length of each
of the six equal-width fields. The curve BIP defines the descriptor
constraints. [Curve encoding](register-curves.md#specification)

Headers `5a` and `5b` are single-byte `SUCCESS` markers. Either one
ends the scan and makes the leaf nonstandard for relay.

For `BIP340SCHNORRVERIFY`, use expectation codes `0–d` for registers
`r0` through `r13`, `e` for literal zero and `f` for literal one.
When all three inputs are registers, use header `54` followed by
four nibbles in order of expectation, key, signature and message.
A source nibble of `f` fails on execution. Otherwise use the five-byte
form with the expectation in the low nibble of the first byte.
The five-byte form with three register inputs fails on execution.

The 45-byte secp256k1 program encodes as follows. The key is
the 32-byte x-only public key committed in the leaf.

| Program bytes (hex) | Assembly or directory field |
| --- | --- |
| `00` | Default memory layout and no routines |
| `55 00 00` | `LOADCURVE secp256k1;` |
| `20 20 <32-byte key>` | `CONST r0 0x…;` with the key as a hex literal |
| `01 40` | `READ r1 64;` |
| `d2 00` | `SIGHASH r2 DEFAULT;` |
| `54 f0 12` | `BIP340SCHNORRVERIFY 1 r0 r1 r2;` |

### Costing and static analysis

#### Storage reservation

The default layout reserves 520,000 payload bytes and 2,000 bytes
of fixed metadata for the 1,000 two-byte lengths. It has no cursor storage.

For an explicit layout, sum `slot_count × bytes_per_slot` over the
region descriptors to get `region_slot_bytes`. A fixed-width slot
reserves its width in bytes. A variable-width slot reserves its
maximum width plus two bytes for its length. Reject a sum over
**520,000 bytes**. For example, an explicit `bytes520*` region
can hold at most 996 slots.

Cursor ages use separate fixed storage. The limit of 255 cursors
bounds this storage at 1,020 bytes even when the regions use all
520,000 bytes. Each declared cursor starts at age zero.

In either layout, a region cannot borrow another region's capacity.
The directory, fifteen registers, one saved set of fifteen registers
for `RESTORE` and bounded control state are additional fixed costs.
At most 255 routine calls can be active. Every call from a routine
enters a strictly earlier stored body, and only main can start a
restoring call.

The initial live values can use zero-backed allocation. Unused
payload bytes need no initialization. Filling a memory region incurs its
declaration charge with no per-slot execution charge.

#### Structural scan

Before scanning instructions, decode and authenticate the entire
program, validate the full directory including all routine ranges,
and apply the program and directory charges. Scan each stored routine
body once in directory order, including unused routines, then scan main.
Scan both arms of each conditional and one copy of each loop body.
Record each fully scanned body's maximum local IF and loop depths.
Scan a call's operands without descending into its target.

A memory operation with a register nibble of `f` (`bf 40` through
`bf a6`) fails the scan. Reject `5e` at an instruction boundary in
a routine, even in an unselected branch.

For standalone calls and each record in a batch, require a declared
target ID and read its entire argument list. Reject truncated fields,
nonminimal integers, literal arguments longer than 520 bytes and
undeclared cursors.
The ID and argument bytes are operand data. For a batch, require at
least one record and a terminator within the enclosing body unless
the scan has already stopped at a [success marker](#scan-for-success).

Main can call any declared ID. In a routine, compare the starting
byte offsets of the two stored bodies after resolving aliases. A
target whose body starts strictly before the caller's body is an
ordinary call. A target at the same or a later offset is a `SUCCESS`
marker. Apply this comparison immediately after scanning each
complete record, including inside a skipped branch. All aliases of
the calling body therefore give the same result.

At each executed call, add the target body's local maxima to the
currently active depths. Fail if either sum exceeds 32 IFs or four
loops, respectively. Apply the check again at each nested call.
Neither a call nor a batch adds an IF or loop level.

For a memory age in `f0–f7`, consume one further byte. For `ff`,
consume a shortest-form uint32 ULEB128. For `f8`, read two such
integers and require a nonzero selector bound to the instruction's
region. In every cursor operand, including in skipped branches
and unused routines, reject an undeclared ID. The scan neither
moves cursors nor checks live ages.

##### Scan for SUCCESS

Starting at the first byte of each code body, read instructions in wire
order. The following encodings at an instruction boundary are reserved
as `SUCCESS`. All ranges are inclusive and hexadecimal.

| First byte | Second byte | Reserved symbols |
| --- | --- | --- |
| `f0–ff` | None required | 16 headers in one unused primary family |
| `51`, `5a`, or `5b` | None required | Three unused headers in family `5` |
| `b0–bf` | `02–0b`, `0d–15`, `18–23`, `25–29`, `2c–31`, `33–3f`, `a7–af`, or `c0–ff` | 128 unassigned operations, each with all 16 low nibbles |

On reading the first complete marker in a routine or main, stop the
scan and accept the whole leaf, even in an unused routine or unselected
branch. All remaining code bytes may have any value, including later
routines and main. No instructions execute and the normal exit checks
do not apply. Any earlier failure still rejects the leaf.

The same rule applies to a [complete call record](#structural-scan)
that targets its own or a later stored body. In a batch the scan
stops at that record, before reading the next ID or terminator.

In family `d`, second bytes `37`, `3f` and `4f` are structural
markers. They reserve two strings and one transaction field.
A missing second byte fails the scan. The encoding `bf 32`
also fails the scan because `PATH TAPBRANCH` requires a register
destination.

A [grouped ALU](#grouped-alu) header `80–8f` followed by
`f8–ff` and `20–ff` forms a marker. Either missing byte fails the
scan. A Boolean literal outside the assigned range is checked only
when execution reaches the instruction.

A complete four-byte `REDUCE` with mode code 6 through 15 also
forms a marker. A truncated `REDUCE` fails the scan.

A family `2` header followed by `ff` is a complete marker.
An unassigned numbered `LOADCURVE` also forms a marker.
Read the entire shortest-form CompactSize curve ID first.
A missing, truncated or nonminimal ID fails the scan. A nonzero
width after `55` frames exactly six fields of that width as data.
If a family `b` header is the final byte of a code body, the
missing operation byte causes the scan to fail.

For every preceding instruction, use its wire layout to locate the
next boundary. Consume fixed-width operands, vector selector bytes
and length-prefixed literals as data. CompactSize lengths
must use their shortest encoding. Each operand and code body must fit
within its enclosing byte range. A truncated field or a length that
extends past the end of the enclosing body fails the scan.

For `CONST`, check the length encoding and skip the entire payload.
Only execution enforces the 520-byte value limit. This lets a program
[embed data](#embedding-data) larger than a register and read it in
pieces. A complete 521-byte `CONST` in an unselected arm passes the
scan. A 521-byte literal argument to a [call](#calls-and-batches) in
the same arm fails the scan.

The scan rejects the following encodings even in an unselected
arm or unused routine.

* `SHA256STREAM` with an explicit state byte of `a0` or a separate
  explicit-state selector count below six. Also reject a nonzero
  update width and [unassigned stream codes](register-script-introspection.md#instruction-layout)
  `c8–ff`.
* `VERIFY_EQUAL` with tag `ff` and a length below 127.
* Four-byte `SLICE` with a nonzero width code that gives the default.
* Six-byte `PROGRAM` slice with both immediates in 0–255.
* Six-byte scalar `SLICE` with a register source in `00–0e` and an output
  width equal to the default, two, four or eight bytes.

For `IF`, read the condition selector and both lengths and check
that both bodies fit. Scan the true body first, then the false body.
For `REPEAT`, check that the declared body fits and scan it once,
regardless of its last ordinal. Resume after the bodies unless the
scan has terminated. On descent, at most 32 IFs and four loops may
enclose the current position. These limits also apply in unselected
arms.

For example, `f0` at an instruction boundary is a complete marker.
In `52 f0` the scan consumes `f0` as the source of `VERIFY`. That
unassigned selector fails only if the instruction executes. Likewise,
the scan skips the declared number of vector selectors even if it
exceeds 64. Execution enforces the vector limits, resolves operands
and checks register contents, memory entries and witness reads.

#### Work accounting

For each `0xda` input, let `W` be its serialized witness size, including
the item count, length prefixes, transmitted program and any annex.
The input also occupies 41 stripped bytes (164 WU). Authenticate the
decoded program and read its directory header before executing scripts.
An explicit `BUDGET` sets the absolute allowance in compute units (CU).
It can be 0 through 4,000,000 inclusive. An explicit zero cannot fund
even the mandatory program entry debit.

```text
base_i      = 164 + W_i
allowance_i = BUDGET_i if present, otherwise base_i
extra_i     = max(0, allowance_i - base_i)
ticks_i     = 4 * allowance_i
effective_transaction_weight = physical_transaction_weight + sum(extra_i)
effective_block_weight       = physical_block_weight + sum(extra_i)
```

Sum over `0xda` inputs in the transaction or block respectively. Reject
a block with effective weight above **4,000,000 WU**. Include the full
physical block weight, including the header, transaction count and
coinbase. Apply the ordinary signature-operation limits. A smaller
declaration saves no physical weight. Unused ticks give no refund.

Only an authenticated `0xda` header supplies an allowance under this
rule. Other inputs, including unassigned versions and the empty witness
of a sibling, count at physical weight and supply no ticks. Future
activations must preserve each existing allowance and weight charge.
They may impose additional restrictions. Never reinterpret a later
leaf’s bytes as a contribution to a `0xda` input.

Debit each input’s own balance before performing the work. Each
participating input pays `ceil(D/8)` once for its authenticated decoded
program of `D` bytes, including a program that reaches structural
`SUCCESS`. Debit one tick per encoded region descriptor and per routine
while reading the directory. Initializing cursors costs no ticks.
Their encoded declarations are included in `D`. The default layout
has no region descriptor charge.
Debit one tick per executed instruction, including each executed
`REPEAT`, `CALL` and `IF`. An unaffordable debit fails the transaction
before the priced operation. Unused ticks expire at input exit.
Future opcodes in this leaf draw on the same input balance.

Use `U(x) = ceil(x/8)`, with `U(0) = 0`. For a SHA256 message of `x`
bytes use `B(x) = ceil((x + 9)/64)`. All debits below **add** to
the dispatch charge. [Execution page reads](#execution-page-reads)
constrain the presentation without adding a tick debit.

An unframed `JOIN` with exactly one scalar selector (`MOVE`) costs
only dispatch. No vector traversal or output fee applies. A single
group selector and every framed vector pay the usual fees.

For every other vector operand, let `q` be the number of encoded selectors
and `m` the total number of segments they contribute. Charge
`U(q) + U(m)` for that instruction. A scalar selector contributes one
segment even when its value is empty. A group selector contributes
one segment per selected value. Four scalar selectors therefore cost two
ticks for traversal. An empty vector costs zero for traversal.
For `SHA256STREAM`, let `L` be the incoming pending byte count
(zero for `IV`) plus the serialized length of the segments, including
`8 × m` length bytes for `FRAMED`. Charge only the blocks processed by
the current call. Include the length bytes in the `JOIN` output size.

| Operation | Additional ticks |
| --- | --- |
| `SHA256STREAM UPDATE` | `floor(L/64) + U(m)` |
| `SHA256STREAM FINALIZE`, including `HASH` | `B(L) + U(m)` |
| `MOVE` (unframed `JOIN` with one scalar) | Zero |
| All other `JOIN`, `SLICE` | `U(output bytes)` |
| `REPEAT` | `U(body bytes)` each time execution enters the loop, plus all executed body instructions |
| `DIGITS` | Number of digits |
| `VERIFY_EQUAL`, `EQUAL` | `U(max(len(a),len(b)))` |
| `SIGHASH` | 25 |
| `CONST`, `SPECSTR` IDs 0–6, `ARG` | `U(value bytes)` |
| `TXGET`, `SPECSTR` IDs 16–22, both forms of `TRIM` | Zero |
| `LOADPATH` | `U(32 × depth)` |
| `PATH TAPBRANCH` | `1 + U(2 + count) + 4 × count` |
| `BREAD`, `BWRITE`, `WRITE`, `PUSH`, `PUSHFRONT`, `POP` and `POPFRONT` | `U(value bytes)` |
| `COUNT` | Zero |
| `CALL` | `1 + U(value bytes)` per argument, plus all executed callee instructions |
| `BATCH` | Each record pays the full cost of a standalone `CALL`, including its dispatch |
| `LOAD32` | 1 |
| `LOADCOMPACT`, `PACKCOMPACT` | `U(CompactSize encoding bytes)` |
| `UNPACK`, `PACK` | `U(max(input bytes, output bytes))` |
| `NOT`, `VERIFY`, `BOOLAND`, `BOOLOR` | Zero |
| `XOR`, `AND`, `OR`, `INVERT`, `BYTEREV` | Zero |
| `MUL` | 1 for the full product, including both writes |
| `MULADD` | 2 for the product, both additions and both writes |
| `LOADCURVE` | Zero for an ID. For an explicit descriptor of width `w`, `U(1 + 6w) + 4 × U(w)²`. |
| `BIP340SCHNORRVERIFY` | 199 for ID 0, 2,999 for ID 1 or the initial selection, and `max((10w + 4) × U(w)², 199 + w × (50 + 4 × ceil(w/4)²))` for explicit parameters. |
| `READ`, `JOIN_BITS`, both forms of `SIZE`, `ADD`, `SUB`, `NUMEQUAL`, `LT`, `REDUCE`, `IF`, `TIMELOCK` | Zero |

An inline memory selector (`40–7f`) costs the same as a register
selector. Resolving it adds no ticks. The instruction's own charges
and any vector traversal charges still apply. For example,
`REDUCE L1 r0 m0[0] m0[1] 8;` costs one tick even for two 520-byte
inputs. Copying one of those values with `MOVE r0 m0[0];` also costs
one tick. The explicit `BREAD r0 m0 0;` costs 66 ticks including dispatch.

The destination `push(m0)` and vector groups `pop(m0):N` pay the
containing instruction's charges.

Both call modes pay the same prices. Charge each argument before
writing its value. Returning and restoring registers have no separate
charge. A batch pays one dispatch for its header and one per call
record. Each of these counts as a dispatch for execution counters.
Charge every executed call, including repeated calls to shared code.

A signature digest cache hit does not change the charge. For the
[empty program at depth zero](#witness-and-leaf-framing), a six-byte
witness gives this input 170 CU by default. It spends one entry tick
and leaves 679 ticks.

For **CHAIN**, let `p` be the number of expanded prefix segments, `P`
their total byte length, `w` the counter width, `n` the digest width and
`r = end − start`. After validating the operands, debit the following
once in addition to dispatch and vector traversal.

```text
1 + U(p + 2) + r × B(P + w + n) + U(max(r − 1, 0) × p)
```

This charges the padded full preimage on each round and groups repeated
segment visits once per invocation. The zero-round case pays setup.
An implementation may prepare the SHA-256 prefix once and copy its
state on each round.

For **addressed PATH**, `P` is the byte length of the single prefix operand,
`d` is the depth, and `f` is one if the initial leaf is hashed or zero
otherwise. In addition to dispatch, debit the following once.

```text
1 + U(2 + d) + (d + f) × (B(P + 2×w + 2×n) + 1)
```

Use the parent message price for the optional initial leaf. This
overestimates its compression count by at most one block. Actual
digest inputs, child order and the hash-block diagnostic counter use
the real preimages. For `PATH TAPBRANCH`, count a 128-byte logical
preimage for each parent, including the two tag digests. A precomputed
tag state leaves its price unchanged. Debit the entire fold before the
first hash.
[Tariff derivation and corpus comparison](studies/chain-path/pricing.md)

#### Execution page reads

Apply this check only to an input authenticated as
[scheduled compact Zstd](p2mr-program-compression.md#p2-page-schedule). The schedule must
support the actual execution of this spend in addition to all
[match reads](p2mr-program-compression.md#match-reads). Raw programs
and resident compact Zstd inputs have no page constraints.

Use the schedule's inclusive `end[p]` and page numbering from the
start of the decoded program, including its directory. Begin each
input with `frontier = 0`. For each logical read at byte offset `x`,
in order, apply the following rule regardless of physical storage.

```text
p = floor(x / 2048)
frontier = max(frontier, p)
require end[p] >= frontier
```

A forward jump passes through all intervening pages and applies
their slot replacements. A backward read leaves the frontier fixed.
Reading an overwritten page fails the input. There is no reload.
Read fields in wire order. For a nonempty contiguous field, checking
each intersected page once in increasing order is sufficient.

* Visit the header and operands of each executed instruction, including
  selectors, length fields and literal bytes. For `IF`, visit both
  lengths and execute only the selected arm. For `REPEAT`, visit its
  header once per entry and execute its body once per iteration.
  Skipping a body generates no instruction reads from that body.
* `SIZE` with `PROGRAM` uses the authenticated length `D`. Only the
  three instruction bytes generate execution reads.
* For a `PROGRAM` slice, finish reading the instruction, then visit
  the source bytes in increasing offset order, even for cached data.
  A backward read needs the source pages to remain live. A forward
  read can evict the page needed for the next instruction. Copy each
  part of the result before its page can expire.
* For `CALL`, finish reading the record including its arguments,
  execute the resolved routine body at its original offsets and resume
  at the caller's next instruction. Apply this rule at every depth.
  Aliases share body offsets. Looking up a descriptor, returning and
  restoring registers generate no program reads.
* For `BATCH`, visit the header, then read and execute each call
  record as above. Visit the next ID or the `ff` terminator only after
  the preceding call returns.
* Authentication, directory parsing, and structural scans generate no execution reads.
  Structural `SUCCESS` has no execution reads. It still requires a
  fully decoded, authenticated program and a valid schedule for
  all compression matches.

## Rationale

### Why these work prices

The 164 CU base corresponds to the 41 stripped input bytes. Counting
`max(164 + W, allowance)` for each RegScript input and physical weight
for everything else bounds execution by 16,000,000 ticks per block.
For example, a 372 WU transaction whose only input occupies 190 WU
and declares 4,000,000 CU weighs 4,000,182 WU under this rule and
cannot fit. Before committing a budget at funding time, leave room
for block and transaction overhead, outputs and any extra inputs
needed to pay fees. Adding a fee input cannot increase the allowance
of an existing input.

The draft permits declarations up to 4,000,000 CU. A lower ceiling
for a single declaration, such as 98% of the block limit (3,920,000 CU),
remains an open design choice. Wallets would still need to check
whether the complete spending transaction fits.

Recompression can reduce a default allowance. A declared allowance
stays fixed, but a shorter witness may now require more excess weight.
Recheck every changed input and the effective weight after re-encoding.
Transaction hashing, decoding and ordinary Bitcoin validation have
their own costs. [Measurements and limits](studies/normalized-ops/executed-work.md) ·
[Block bound](lean/RegScript/Compute.lean)

An instruction can read an inline source directly from its memory
slot without copying it into a register. A memory entry used as a
word must contain eight bytes, with no address alignment requirement. Implementations
can decode the bytes in little-endian order at any slot offset.

The pricing goal is to bound worst-case validation time. A high price
can limit the number of useful spends per block even when validation
is fast. Before activation, compare blocks dominated by one operation
with mixed workloads across CPUs, including portable and accelerated
implementations. Include repeated `FILL(0)` initializations with both
fresh zero-backed memory and reused buffers that need clearing.

The dispatch tick covers every `REDUCE` mode through 520 byte pairs.
[Byte reduction measurements](studies/arithmetic/reduce.md)

The named Schnorr prices include dispatch and cost 200 ticks for
secp256k1 and 3,000 for P-521. Those prices limit a block to 80,000 or
5,333 checks, respectively, before shared costs. The explicit-curve price
also accounts for scalar width and the number of 32-bit limbs in a
modular product.
[Calibration and replay](studies/pricing/README.md)

### Instruction and witness layout

#### Why group instructions by operand shape?

Fifteen registers and `push(m0)` give exactly sixteen destinations.
Putting the destination in the low four bits saves a separate byte
and leaves the high four bits to select a family. Instructions without
a destination, such as `VERIFY` and `CALL`, can use the whole first byte
to identify the operation.

Instructions with similar operands can share a family. For example,
the second byte of [a unary instruction](#unary-operations-and-field-reads)
holds both the operation and a source register. `BYTEREV r2 r1;` takes
two bytes (`d2 c1`). Source code `f` signals a full selector in the
next byte, so `BYTEREV r2 m0[0];` takes three (`d2 cf 40`). The
scanner can locate the next instruction without reading any values.

#### Why pack two sources together?

With two seven-bit selectors in two bytes, only two bits remain for
the operation. That fits four operations. To fit all ten
[binary ALU operations](#grouped-alu) without a fourth byte, the
encoding uses two properties of the operands.

* Some literals are interchangeable. `ADD` can use one code for
  `b0` and `z8` because both mean zero. `EQUAL` needs distinct codes
  because it compares byte strings of different lengths.
* Commutative operations need only one order for a pair of different
  selector groups. `ADD r3 r8 r0;` and `ADD r3 r0 r8;` therefore share
  the bytes `83 00 08`. Subtraction and less-than preserve the order.

Grouping selectors in eights leaves three bits in each operand byte
to select a member. The other ten bits select one of 1,024 slots.
The ten operations and their group pairs need 996 slots. That fits
even two indexed memory reads in three bytes including the header.
Sorting within a group would save no bytes.

After reading both operand bytes, the scanner can recognize the 28
reserved slots without decoding either selector. An executor can
compute the assignment or look it up in a 2 KiB table.
[Encoding alternatives and measurements](studies/encoding/alu.md)

#### When can instructions share an encoding?

An unframed `JOIN` with one scalar copies its source, so `MOVE r0 b0;` and
`JOIN r0 b0;` share the bytes `60 01 10`. Likewise, `HASH`
is a [stream finalization](register-script-introspection.md#instruction-layout)
from the SHA-256 initial state. Packing a short selector count beside
the digest width lets `HASH r1 32 r0;` take three bytes without a
separate opcode or an explicit state operand.

#### Calls and shared bodies

A routine ID always fits in one byte, even when a program declares
all 255 routines. This leaves `ff` free to end a batch. Each batched
call saves one opcode byte. The whole batch adds two bytes for its
header and terminator, so three or more calls save space even if
every call has a different target. A surrounding `REPEAT` can mix
batches and standalone instructions.

Each ID describes its inputs and outputs once. An ID with up to
fourteen arguments and no results needs only the packed size and
arity. Up to fourteen consecutive results starting at `r0` fit in
the extra byte. A mask lets one routine pass values to the next in
`r0` and `r2` while keeping the caller's `r1` live across both calls.
Aliases can choose different results from the same computation.

Strictly decreasing body positions rule out recursive calls and bound
the return stack. A routine may still call an earlier body many times,
so each visit pays for all the work it executes. A short `REPEAT` can
call a routine that contains a long sequence of other calls. The
routine inherits the loop's ordinal. Reserving calls to the same or
later bodies as `SUCCESS` leaves room for a future soft fork to define
other control flow.

Declaring cursors beside their regions fixes each binding for main,
routines and batches. A batch can resume a traversal or start one
with an absolute age on its first access. Packing the count into
the width code lets a region with no cursors omit a count byte. The
first 63 cursor IDs use a one-byte selector in either mode.

#### Witness fields and repeated hashing

When the program knows a field's width, [`READ`](#op-read) can consume
it directly from the signature. A length prefix on every field would
repeat that information in the witness. For variable-length fields,
`ARG` uses a length prefix so that a policy can distinguish an empty
signature from a present one.

[`CHAIN`](#op-chain) and [`PATH`](#op-path) encode the address fields
and digest width once for a sequence of hashes. A loop of individual
hash instructions would also have to construct the address for each
round or order the children at each level. The width tells the verifier
how many bytes to read for each witness element, so the spender can
supply a standard signature in its original order.
[Comparison with explicit loops](studies/chain-path/README.md)

#### Multiword arithmetic

Wrapping addition and subtraction let a program propagate carries
and borrows between words. After
`ADD r2 r0 r1;`, `LT r3 r2 r0;` detects a carry. Before subtracting
`r1` from `r0`, `LT r3 r0 r1;` detects a borrow.
`MULADD` combines a limb product, a partial sum and a carry in one
instruction. `MUL` saves three bytes when both addends are zero.
[Arithmetic measurements](studies/arithmetic/README.md)

#### Room for extensions

Of the 19 one-byte `SUCCESS` headers, 16 form one complete family,
`f0–ff`. This leaves room for a future instruction to
select any register or `push(m0)` in its first byte. Compared with
a two-byte header, this saves one byte per encoded occurrence.
Family `b` has 128 unassigned operation bytes. The
[wide loop proposal](register-script-widerepeat.md) uses the separate
header `51`.

The reserved `SUCCESS` encodings let future soft forks assign
instructions independently. If older nodes rejected a marker in a
routine, a soft fork could never enable that instruction there.
Scanning instruction boundaries preserves every byte value in literal
data. Wallets should check every leaf they fund for `SUCCESS` markers,
including call targets, until the rules they rely on activate.
[BIP 342 upgrade mechanism](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#specification)

### Relay policy

Relay policy should use effective weight for size limits and fee rates.
Check these limits using the authenticated budget headers before
running scripts. Otherwise a physically small transaction can
request almost a block of work and fail on its final instruction.
A separate relay limit on the ratio of extra to physical weight
remains open pending measurements of legitimate workloads.

Keep spends of unassigned leaf versions out of the mempool until
the node can check the assigned rules. This policy does not make
authenticated unknown leaves invalid in a block.

For relay, a node that encounters any `SUCCESS` marker in
a routine or main should treat the spend as nonstandard before attempting
[program normalization](p2mr-program-compression.md#peer-policy).
An upgraded node may execute instructions and require different
pages where the older node stops at the marker. Its canonical
schedule can therefore change. Both nodes check the complete stream
and commitment. The older node imposes no execution lifetimes or
requirement to use the pages kept by the supplied schedule.

### Timelock modes

Encoding the mode in the operation number commits each timelock to its
clock and unit even when the amount comes from the witness. Wallets must
still account for the single `nLockTime` per transaction and `nSequence`
per input when combining spending conditions.
[Miniscript timelock type mixing](https://github.com/bitcoin/bips/blob/master/bip-0379.md#timelock-type-mixing)

### Why make position optional?

The TapLeaf hash already separates different leaves. Within one leaf,
two checks using the same key and transaction digest can accept the same
signature. Sometimes this is intentional. When each check needs its own
authorization, the signer and verifier must agree on what distinguishes
the messages.

The [2019 Tapscript discussion](https://www.learnbitcoin.com/archive/t/2019/signing-checksig-position-in-tapscript)
considered always signing the position of the signature check. This
protects distinct checks by default, even when the author overlooks a
reused key. It cannot distinguish two paths that join at one check.
A last-executed `CODESEPARATOR` can mark those paths before they join,
but a later separator overwrites that distinction. Accumulating all
separator positions would make signers reconstruct the executed path.

Register Script separates message construction from verification.
A program can compute a digest once for several signers, or compute
different digests in two branches and pass either to the same verifier.
Binding the verification instruction would require changing how the
verifier consumes an already constructed message. Always binding the
`SIGHASH` instruction would prevent two independently written branches
from requesting the same standard digest at different offsets.

The interpreter already knows the decoded byte offset of each
`SIGHASH`. Using it avoids a separate layout walk to count instructions
inside expanded loops. Repeating that walk at many sites could make
the total work quadratic in program length. With `CODEPOSITION`, each
site has one position across iterations and calls. Distinct sites in
a shared routine retain distinct positions.

The tradeoff is explicit. If a signature must authorize only one of two
branches in a leaf, omitting the bit at both sites can let a signature
move between them. Compute a positioned digest in each branch before
they join, or bind the branch choice as described below. A caller
position alone would collapse distinct sites in a callee and still
would not distinguish repeated visits from one call site.

### Separating signature messages

For arbitrary separation, agree on a domain string and an unambiguous
encoding of the context. For example, two calls to one routine can
require different signatures from the same key. Main sets `r4` to the
ASCII bytes `RS/role/v1` and `r5` to one byte, `01` before the first
call and `02` before the second. With the key in `r0` and secp256k1
selected, the routine executes

```text
READ r1 64;
SIGHASH r2 DEFAULT;
HASH r3 32 r4 r5 r2;
BIP340SCHNORRVERIFY 1 r0 r1 r3;
```

The signer signs `SHA256("RS/role/v1" || role || digest)` for each role.
This application-defined message leaves the signature epoch and
extension format fixed by the leaf. The same construction can use a fixed-width iteration counter
or a transcript hash. Length-prefix variable-width fields, and derive
or check the context in the program. An unchecked witness label could
be repeated at both checks.
[Complete two-role program](web/wasm/signature-labels.reg) ·
[Signing example](web/wasm/policy_samples.py)

## Backward Compatibility and Deployment

This proposal gives an unassigned P2MR leaf version additional validation
rules. P2MR validators that implement BIP 360 alone accept authenticated
future leaf versions. Register Script can activate with BIP 360 or
later by soft fork. Raw programs work without the compression proposal.

The example version and tariff are proposed parameters. Activation and a
final assignment require separate coordination. The curve instructions, the
per-input allowances and 64-bit numeric rules are part of the
initial leaf definition. Increasing the allowance after activation could
admit spends that failed the active work limit.

The [legacy hash draft](register-script-legacy-hashes.md) would assign
the `bD 10` and `bD 0d` success markers in `0xda` under a later soft fork.
Both versions of the rules read the same header and charge the same
effective weight.

### Program transport

The [compression draft](p2mr-program-compression.md) tries raw
authentication first. Tapscript (`0xc0`) is raw only. Unassigned versions
can authenticate a compressed program. Compressed programs use compact Zstd (`04`).
Through 131,072 decoded bytes one compressed block can use the full
output as history. Larger programs use blocks of at most 16 KiB and a
schedule for 64 slots of 2 KiB each. Entry costs `U(D)` for every
presentation. The default compute allowance depends
on physical witness size, so relay rechecks the entire transaction.

The schedule travels with the witness. A compiler can arrange code
to shorten lifetimes, and a spender can select pages for the branch
actually taken. For example, suppose main starts on page 64 and a
routine reads all of pages 0 through 63. Skipping the routine can
free a slot. Calling it requires all 65 pages at the arrival of
page 64. Raw works if the larger transaction fits. An author relying
on compression must account for every intended spending path.
[Executable example](demo/test_register_validation.py) ·
[Page size study](studies/stark/page-scheduling.md)

### When does a forward schedule exist?

For a fixed stream and execution, let `last[p]` be the largest of
`p`, the destination pages of matches reading from `p`, and the
frontiers at which execution reads `p`. Each page is live on the
inclusive interval `[p, last[p]]`. A schedule exists exactly when
**at most 63 earlier pages remain live at each arrival**. The new
page needs the remaining slot. This condition concerns one spend.
The exact choice of slots is up to the encoder.

**Proof sketch.** At arrival `i`, every page `p < i` with
`last[p] >= i` must still be available. They occupy different slots
because each older page was still needed when the younger one
arrived. The incoming page needs its own slot before its first byte
is emitted. Conversely, if fewer than 64 old pages are live, some
slot is empty or holds a page with `last[p] < i`. Replacing it cannot
destroy a later read. Induction over the arrivals proves that choosing
the lowest such slot always succeeds when any schedule can.

### Streaming implementation

The schedule bounds decoded page storage to 128 KiB for a forward
execution pass. Authentication and the structural scan may use
separate passes. A validator can retain more pages or the whole
program and check each read against `end`. A smaller physical cache
can require repeated decoding from the beginning even on valid
spends. The logical checks still apply. Keep the scheduled pages
or provide an equivalent work bound for adversarial inputs.

Store routine ranges and return positions as offsets. A fixed stack
of return positions can share the IF and loop storage across calls.
Keep each ID's arity and decoded return mask in the directory.
For `RESTORE`, writes to result registers can go directly to the
caller. Redirect all other register writes, including argument loads,
to one scratch register set. Read the caller's value until the first
redirected write to that register, then read the scratch value.
Ordinary nested calls use the same mapping. Discard the scratch
values on return to main.

Copy any values needed after a page can expire, including explicit
curve descriptors. A field crossing a page boundary can be consumed in
parts before the next slot replacement. Decoder tables, retained
values, directory data and scan scratch space are additional storage.

## Verification

Lean specifies the [instruction behavior](register-script-introspection.md#verification)
and checks the generated C handlers against Clang. Sail checks the
instructions of the linked RV64 verifier. The [proof guide](lean/PROOF_TRUST.md#extended-instructions)
describes the assumptions on the host, memory and verifier exits.

The [linked RISC-V return proofs](lean/PROOF_TRUST.md#public-verifier-execution)
compare the return register, remaining balance and work totals with
the active model. They assume resident memory with a null page tracker,
the documented callback table and readable transaction data. The host
supplies authenticated paths for indexed operations.

The [six-block hashlock walkthrough](posts/checking-the-regscript-binary.md)
illustrates how to read the C source and machine proofs.

[![The Lean program generates the C verifier. The C source model and the compiled RISC-V instructions are each checked against the same Lean specification.](posts/regscript-verifier-proof.svg)](posts/checking-the-regscript-binary.md#proof-map)

## Reference Implementation and Test Vectors

### Structural scan vectors

Assume an authenticated `da` leaf with one empty stream item.
Each row gives **main only**. Prefix it with `00` for the complete program.

| Program bytes (hex) | Result |
| --- | --- |
| `53 11 02 01 52 20 f0` | Succeed. The false arm contains `SUCCESS`. The true arm's failing `VERIFY` never executes. |
| `20 01 f0 52 20` | Fail during execution. The `f0` is a one-byte literal, and `VERIFY` receives the empty string. |
| `20 02 f0` | Fail during the scan. The two-byte literal is truncated. |
| `f0 20 02` | Succeed at the first byte. |
| `20 02 b0 0f` | Succeed after execution. The two literal bytes are data. |
| `10 1f 00` | Succeed after execution. Hash the empty vector. |
| `10 1f` | Fail during the scan. The separate selector count is missing. |
| `10 3f f0` | Fail during execution. The single selector `f0` is unassigned. |
| `10 1f 07 80 01 00 f0` | Fail during the scan. A stream with explicit state `r0` and one selector must use code `02` for raw finalization. |
| `c0 80` | Succeed after execution. The empty register matches the empty literal. |
| `53 11 00 04 c0 ff 01 f0` | Fail during the scan. The skipped arm uses a nonminimal literal length. |
| `30 00 00 00 c0 81 00` | Succeed after execution. A zero-bit slice of `r0` gives one zero byte. |
| `30 80 00 00` | Fail during execution. The inferred byte width is zero. |
| `30 90 00 02 f0` | Fail during the scan. The two-byte width equals the default. |
| `b0 00 00 00 00 01 f0` | Fail during the scan. The short register form can encode this slice. |
| `b0 00 10 00 01 01 c0 81 00` | Succeed after execution. Slice one bit from the one-byte constant zero. |
| `90 20 04 00 c0 81 00` | Succeed after execution. Extract one five-bit digit from the one-byte constant zero. |
| `b0 b1 12 13 c0 88 06 00 00 00 00 00 00 00 c1 28` | Succeed after execution. Multiply two by three and check both eight-byte halves. |
| `80 10 31 b0 0c 01 00 00 00 00 c0 88 ff ff ff ff ff ff ff ff c1 00` | Succeed. All four inputs are the maximum word. Both outputs equal that word. |
| `b0 0c 00 12 13 14 15 c0 88 0f 00 00 00 00 00 00 00` | Succeed. Both destinations are `r0`, so the low word of `2 × 3 + 4 + 5` remains. |
| `b0 0c f0 10 10 10 10` | Fail on execution. The high destination byte `f0` is invalid. |
| `b0 0c 01 12 13 14` | Fail during the scan. The fourth source of `MULADD` is missing. |
| `bf b0` | Fail during the scan. Both source bytes of `MUL` are missing. |
| `b0 40 f0` | Fail during the scan. The second age byte is missing. |
| `53 11 00 04 b0 40 f0 ff` | Succeed after execution. Both age bytes are data in the skipped arm. |
| `d0 4f 52 20` | Succeed at the reserved transaction field. |
| `d0 4c` | Fail during the scan. The output index is missing. |
| `d1 cf` | Fail during the scan. The extended source selector is missing. |
| `d1 cf 02` | Fail on execution. The register selector fits in the low nibble. |
| `b0 30 52 20` | Succeed at the unassigned family `b` operation `30`, before `VERIFY`. |
| `a0 90 00 c0 10` | Succeed. The distance between one zero byte and literal zero is zero. |
| `a0 10 00 00` | Fail on execution. The broadcast literal requires the short form. |
| `90 62` | Fail during the scan. The count and width field is truncated. |
| `70 80 0f 00` | Fail during the scan. The packed path is missing its widths. |
| `e0 af 01 02 00 00` | Fail during the scan. The prefix declares two selectors and contains one. |
| `54 f0 12` | Fail on execution. The empty registers cannot supply a public key, signature and message. |
| `54 52` | Fail during the scan. The register Schnorr check needs two operand bytes. |
| `5b 52 20` | Succeed at the one-byte marker before reaching `VERIFY`. |
| `d0 ef 21 c0 88 00 01 00 00 00 00 00 00` | Succeed. `SIZE r0 z256;` returns the word for 256. |
| `60 02 2a 2c c0 2d` | Succeed. Joining `z16` and `z32` produces `z48`. |
| `80 10 10 c0 28` | Succeed. Adding `z256` and `z128` gives the eight-byte zero word. |
| `2f 01 11 a0 40 40 00` | Succeed. With the directory prefix, charge one entry tick, two for `CONST` and one for `REDUCE`, totaling four ticks. |
| `a0 22 ff 01 c0 82 fe 01` | Succeed. `L1` sums two distances of 255. |
| `a0 22 ff 00` | Fail on execution. The sum 510 does not fit in one byte. |
| `a0 22 11 80` | Fail on execution. The one-byte string `b1` cannot pair with `z2`. |
| `a0 20 20 98 c0 10` | Succeed. `LINF` of two empty inputs gives a single zero byte. |
| `20 02 01 03 21 02 02 01 a2 00 01 88 c2 12 a2 00 01 a8 c2 13` | Succeed. Two bytes and three bits differ. |
| `20 02 01 03 a1 00 01 10 c1 14 a1 00 00 a0 c1 1a` | Succeed. The squared distance from 1 is 4 and the dot product with itself is 10. |
| `a0 20 00 30 52 20` | Succeed at reserved reduction code 6 before the failing `VERIFY`. |
| `a0 20 f0` | Fail during the scan. The final mode and width byte is missing. |
| `b0 03` | Succeed at the unassigned operation byte. |
| `bf 0e` | Succeed at the unassigned operation byte. No source selector is required. |
| `53 12 00 02 52 20` | Succeed. The immediate `b2` selects the empty true arm. |
| `20 01 80 53 00 00 00` | Fail on execution. The register holds one byte instead of eight. |
| `20 01 80 52 00` | Succeed. The byte `80` passes `VERIFY`. |
| `80 31 71 c0 88 01 00 00 00 00 00 00 00` | Succeed. Equal inputs produce the eight-byte word for one. |
| `80 11 70 c0 28` | Succeed. The false result of `1 < 0` equals `z8`. |
| `bf 23` | Succeed at an unassigned operation in family `b`. |
| `bf 40 00 f0` | Fail during the scan. A memory operation requires a named register. |
| `55 00 02` | Succeed at the unassigned curve ID 2. |
| `55 00 fd 02 00 f0` | Fail during the scan. The ID has a nonminimal CompactSize encoding. |
| `80 31 53 c0 81 02` | Succeed after execution. The XOR of the one-byte constants `01` and `03` is `02`. |
| `b0 13` | Succeed at the two-byte marker. |
| `5c 00 f0` | Fail during the scan. The empty directory declares no routine `f0`. |
| `5a 80 52 20` | Succeed at the single-byte marker `5a`, before the failing `VERIFY`. |

### Directory and position examples

These rows give **complete programs**. Assume the default allowance
unless the first byte sets bit 7.

| Program bytes (hex) | Result |
| --- | --- |
| `00` | Empty program. |
| `3f 00` | Reject the long encoding of two zero counts. |
| `3f 08 20 00 00 00 00 00 00 00 52 11 5c 07` | Eight IDs share the body `VERIFY b1`. Main calls the last one. |
| `08 00 f0` | Reject the alias. The first ID must supply a body. |
| `08 2f 0f 52 11` | Succeed. Arity 15 with no returns requires the extra byte. |
| `08 2f 0e 52 11` | Reject the extra byte. Arity 14 with no returns fits in `2e`. |
| `08 2f f0 03 00 52 11` | Reject the mask. The prefix count 2 encodes the same returns in `2f 20`. |
| `08 2f f0 ff 7f 52 11` | Succeed. Returning all fifteen registers requires the mask `7fff`. |
| `08 2f f0 00 80 52 11` | Reject the mask. Bit 15 is set. |
| `10 10 10 f0 b0 52 20` | Succeed at `f0` in the unused first routine. Skip the incomplete instruction in the second routine and `VERIFY` in main. |
| `08 10 b0 f0` | Fail at `b0` in the routine. Its operation byte cannot come from main. |
| `10 10 10 f0` | Reject the directory before scanning `f0`. Only one byte remains for two routine bodies. |
| `00 d2 09` | The `SIGHASH` position is 1. |
| `80 80 01 d2 09` | The allowance is 128 CU. The `SIGHASH` position is 3. |
| `08 20 d2 09 5c 00 5c 00` | Both calls use the same `SIGHASH` at position 2. |

### Call and batch examples

These complete programs use an empty witness stream.

| Program bytes (hex) | Result |
| --- | --- |
| `10 30 20 60 01 11 5c 00 5c 01 c0 11` | Succeed. Main calls `f1`, which calls the earlier `f0`. Both leave `01` in `r0`. |
| `08 3f 11 61 01 00 5e 00 00 01 02 c0 12 c1 80` | Succeed. `RESTORE` returns the argument in `r0` and restores `r1` to empty after the copy. |
| `08 3f 11 61 01 00 5c 00 00 01 02 c0 12 c1 12` | Succeed. `CLOBBER` leaves both the argument and the copy in place. |
| `10 30 0f f1 02 00 61 01 00 20 01 01 5e 01 00 01 02 c0 11 c1 12` | Succeed. Alias `f1` takes one argument and returns only `r1`. The caller recovers its pre-argument `01` in `r0` and receives `02` in `r1`. |
| `10 60 2f f0 00 40 6e 01 01 61 01 12 5c 00 21 01 01 5e 01 ce 11 c1 11` | Succeed. Main calls `f1` with `EXEC RESTORE`. Nested `f0` copies `r1` to `r14` and overwrites `r1`. Returning from `f1` keeps the copy and restores `r1`. |
| `08 20 5c 00 52 20` | Succeed at the self-call in the unused routine, before the failing `VERIFY`. |
| `10 20 00 5c 01 52 20` | Succeed at the call to an alias of the same body. |
| `10 20 20 5c 01 52 11 52 20` | Succeed at the call to a later body. |
| `08 20 5c 01 f0` | Fail during the scan. ID 1 is undeclared. |
| `08 41 5c 00 00 01 f0` | Fail during the scan. The self-call lacks its literal byte within the routine. |
| `10 20 20 52 11 5e 00 f0` | Fail during the scan. A routine cannot use `RESTORE` even when calling an earlier body. |
| `10 31 60 61 01 00 5d 00 00 01 ff ff 5c 01 c1 81 ff` | Succeed. The batch in `f1` passes the literal `ff` to `f0`. The second `ff` ends the batch. |
| `08 20 5d 00 52 20` | Succeed at the complete self-call record before the scan needs a batch terminator. |
| `08 20 52 11 5d ff` | Fail during the scan. The batch is empty. |
| `08 20 52 11 5d 00` | Fail during the scan. The batch lacks its terminator. |
| `08 30 60 01 30 5d 00 ff` | Fail on execution. The batch supplies no ordinal for `i`. |
| `08 30 60 01 30 50 01 03 5d 00 ff c0 11` | Succeed. The batched call sees the two enclosing `REPEAT` ordinals, 0 and 1. |

### Memory layout examples

Each row is a complete program with an empty witness stream.

| Program bytes (hex) | Result |
| --- | --- |
| `80 80 08 50 03 05 50 f9 02 b0 60` | Succeed. Contribute 1,024 CU and push 4 × 250 empty strings to the default `m0`. Appending `b0 60` fails on push 1,001. |
| `01 90 08 e8 07` | Reject the explicit layout. Its 1,000 variable-width slots require 522,000 bytes including lengths. |
| `08 20 52 11 5d 00 00 ff` | Succeed. The batch calls `f0` twice with no arguments. |
| `08 21 52 11 5d 00 01 00 ff` | Fail during the scan. The default layout declares no `c0`. |
| `09 81 30 c0 de 1f 21 52 11 5d 00 01 00 ff` | Succeed. The 520,000 one-byte slots fill the arena. The call reads through `c0`, whose age uses separate storage. |
| `09 81 30 c1 de 1f 21 52 11 5d 00 01 00 ff` | Reject the directory. The 520,001 one-byte slots exceed the arena by one byte. |
| `09 81 30 02 60 b0 a6 00 f8 01 02 b0 40 00 5c 00 b1 40 f8 01 01` | Succeed. The routine writes through `c0+=1`, then main reads through `c0-=1` at age zero. |
| `09 81 30 02 21 c0 10 5e 00 01 02 b1 40 f8 01 01 c0 80 c1 10` | Succeed. The argument advances `c0` to age one. `RESTORE` recovers the empty `r0` and leaves `c0` at one, so main can subtract one and read age zero. |
| `01 81 f0 3f 01 b0 40 f8 fe 03 00` | Succeed. Set `c254` to age zero and read the only entry. |
| `01 81 30 01 b0 40 f8 01 01` | Fail on execution. Subtracting one from age zero would underflow. |
| `01 81 30 01 b0 40 f8 00 00 f0` | Fail during the scan. Selector zero is reserved for literal call arguments. |
| `01 81 30 01 b0 a0 40 f8 01 00 f0` | Fail during the scan. The extended region byte differs from the binding. |
| `01 81 30 01 b0 40 f8 81 00 00 f0` | Fail during the scan. The selector uses a redundant ULEB128 byte. |
| `00 2f 01 11 20 01 22 b0 a2 40 b1 70 c1 81 11 b2 70 c2 81 22` | Succeed. Push `11` at the back and `22` at the front. Two back pops return `11` then `22`. |

### Program size examples

These complete programs use an empty witness stream.

| Program bytes (hex) | Result |
| --- | --- |
| `00 d0 ef 0f` | Succeed. Write `04 00 00 00 00 00 00 00` to `r0`. Charge one entry tick and one dispatch tick. |
| `00 df ef 0f b0 70 c0 88 10 00 00 00 00 00 00 00` | Succeed. Push the size to `m0`, pop it into `r0` and verify the 16-byte program length. |
| `00 60 01 0f` | Fail on execution. `MOVE` requires a scalar and `0f` is unassigned there. |

For a routine shared across five states, concatenate `08 30 d0 ef 0f 22`,
a one-byte length `n`, `n` zero bytes and `5c 00 d1 b0`. Main
loads the literal into `r2` and calls `f0`. The routine writes the
program size to `r0`. Main then writes its CompactSize encoding to
`r1`. For `n` from 240 through 244 the decoded lengths are 251
through 255 bytes. The routine bytes stay fixed. As the program
grows from 252 to 253 bytes, `r1` changes from `fc` to `fd fd 00`.

### Program slice examples

These complete programs use an empty witness stream.

| Program bytes (hex) | Result |
| --- | --- |
| `00 30 8f 00 05` | Succeed. The five bytes in `r0` are the whole program. |
| `00 53 20 05 00 20 03 61 62 63 31 8f 07 03 c1 83 61 62 63` | Succeed. Read the skipped literal at offset 7. |
| `00 50 01 04 30 cf 00 01 c0 81 50` | Succeed. Read `00` then `50` on the two iterations. |
| `00 30 8f 01 05` | Fail on execution. The range extends past the program. |
| `00 b0 16 00 00 00 05 f0` | Fail during the scan. Both immediates fit in one byte. |
| `00 30 cf 00 01` | Fail on execution. Indexed access requires an active loop. |

For a wide indexed example, start with `00 20 fd 08 02` and 520
literal bytes. Append `50 01 06 b1 17 00 00 15 04`. The two visits
copy 260 bytes each into `r1`, starting at offsets 5 and 265.
The second range ends exactly at the loop header.

### Special string examples

Each row is a complete program with an empty witness stream.

| Program bytes (hex) | Result |
| --- | --- |
| `00 db 30 11 7f 0b 0b 00` | Hash two copies of the `TapLeaf` digest and the empty `r0` into `r1`. |
| `00 d0 32 52 20` | Fail on execution. The assigned ID loads a value and `VERIFY` receives the empty string. |
| `08 20 d0 37 52 20` | Succeed at unassigned ID 7 in the unused routine. |
| `08 10 d0 f0` | Fail during the scan. The routine ends before the ID. |
| `00 20 ff 52 20` | Succeed at the two-byte marker `20 ff`, before `VERIFY`. |
| `00 20 02 ff 03 52 20` | Fail on execution. Both `ff` and `03` are literal data. |

### Reference interpreter and fixtures

The reference interpreter authenticates and scans the leaf, executes
programs with no success marker, and reports the charged work. Its
transaction context receives the spent outputs and transaction
aggregates from the caller.
[Physical witness and transaction entry](demo/register_validation.py) ·
[Python interpreter](demo/register_vm.py) · [C11 interpreter and memory bound](interpreter/README.md) ·
[Indexed hashing](demo/indexed_hash.py) ·
[Policy values](demo/register_policy.py) · [Transaction checks](demo/register_auth.py)

The playground replays the [scan vectors](#structural-scan-vectors)
in both the WebAssembly interpreter and the debugger. Run
`make -C interpreter check-packed` to check these vectors and the
[call examples](#call-and-batch-examples) against the C and Python
interpreters.
[Conformance cases](demo/test_register_packed.py) ·
[Program size comparisons](studies/encoding/README.md#measured-program-sizes) ·
[Native timings](studies/pricing/README.md#signed-transaction-replay)

From the repository root, replay the 157-byte verifier with
`python3 demo/register_stream.py --bip`. Its unpadded signed example
uses an 8,052-byte witness. Its 392 instructions plus entry spend 8,007 ticks
and leave 24,857 ticks under its default reservation.
[Signed vector](demo/vectors/fips205_deque_spend.json) ·
[Authenticated memory region and routine cases](demo/test_register_deque.py)

### Signed spending policy examples

These depth-one policies combine [timelocks](#timelocks), branching and
Schnorr signatures with the standard SLH-DSA-SHA2-128s verifier or a
26-chain, radix-32 one-time Winternitz (WOTS) verifier with digit sum 543. Each witness
includes the stream, program and control block and funds execution
without an annex. The table gives the program and serialized witness sizes
for the signed examples.
[SLH-DSA verifier](slh-dsa-sha2-128s-script.md) ·
[One-time Winternitz verifier](one-time-wots.md)

| Spending condition | Program bytes | Serialized witness bytes |
| --- | ---: | ---: |
| Standard SLH-DSA-SHA2-128s | 157 | 8,052 |
| `TIMELOCK ABS_HEIGHT b1;` and SLH-DSA-SHA2-128s | 159 | 8,054 |
| `CONST r0 0x00f15365; TIMELOCK ABS_TIME r0;` and SLH-DSA-SHA2-128s | 165 | 8,060 |
| `TIMELOCK ABS_HEIGHT b1;`, WOTS and exactly two of three Schnorr cosignatures | 220 | 838 |
| WOTS, or Schnorr recovery with `TIMELOCK REL_BLOCKS b2;` and a SHA-256 hashlock | 174 | 663 (WOTS), 340 (recovery) |
| WOTS, or Schnorr recovery with `TIMELOCK REL_TIME512 b2;` and a SHA-256 hashlock | 174 | 663 (WOTS), 340 (recovery) |

The 157-byte SLH-DSA program costs at most 12,278 ticks, including
20 ticks for entry. The default memory layout has no descriptor
charge. Each of the seven 32-byte checksum reductions costs one tick.
Each `BYTEREV` that puts the result in digit order also costs one tick.

Starting main with `56 11` adds `TIMELOCK ABS_HEIGHT b1;`.
The header `56` selects absolute height and `11` selects the one-byte
constant with value 1. Entry still costs 20 ticks. The extra dispatch
raises the upper bound for a valid signature to 12,279 ticks. The
8,054-byte witness funds 32,872 ticks.

The absolute-time example starts main with
`20 04 00 f1 53 65 58 00`. The first six bytes load the timestamp
1,700,000,000 into `r0` as a Script number. The final two bytes
execute `TIMELOCK ABS_TIME r0;`. The check accepts `nLockTime = 1700000000`
and rejects `nLockTime = 1699999999` for a nonfinal input. The two
extra dispatches and the timestamp literal raise the upper bound to
12,282 ticks, including 21 entry ticks.

The cosigner example selects secp256k1 and uses `SIGHASH` with
`DEFAULT` once for all three keys. It reads one length-prefixed
signature slot per key in program order with `ARG`. An empty slot
consists of a single `00` length byte and contributes zero.
For each occupied slot the program runs `BIP340SCHNORRVERIFY` with
expectation `1` before counting the signature. Exactly two valid
signatures satisfy the cosigner condition.
A third signature fails the count if valid and fails verification if
invalid. The WOTS and SLH-DSA verifiers enforce root equality with
`VERIFY_EQUAL`.

Both recovery examples use `SIZE` to branch on the length of the
selector read by `ARG`. An empty selector chooses Schnorr recovery.
The immediate WOTS branch uses `VERIFY_EQUAL` to require exactly
the single byte `01`. On the Schnorr branch, `57 12` requires two
blocks, with `nSequence = 0x00000002` in the signed spend. `59 12`
requires two 512-second intervals (1,024 seconds), with
`nSequence = 0x00400002`. Each recovery branch also checks the SHA-256
digest of a 32-byte preimage and the first 20 bytes of SHA-256 of the
supplied x-only key.
It reads the 64-byte signature directly and runs `BIP340SCHNORRVERIFY`
with expectation `1` on secp256k1 over the digest for the `DEFAULT` hash type.
[Signed policy tests](demo/test_register_policy.py)

A minimum threshold tests whether the verified signature count falls
below its target with `LT` and negates the result with `NOT`.
A range `lo ≤ x < hi` combines `NOT(x < lo)` and `x < hi` with
`BOOLAND`. Intermediate results can be reused from named registers,
indexed with `BREAD` and `BWRITE`, or saved and restored with a
named `PUSH` and `POP`. Descriptor translation, witness
synthesis and Miniscript type and satisfaction analysis remain
compiler work. [Miniscript policy fragments](https://github.com/bitcoin/bips/blob/master/bip-0379.md#translation-table)

Run the signed policy tests from the repository root with
`python3 -m unittest discover -s demo -p test_register_policy.py`.

## Further reading

[Transaction fields and streaming SHA-256](register-script-introspection.md)
gives the wire fields and hash-state formats, along with examples of a
vault output check, subtree replacement and framed transcripts.

The [assembly guide](web/editor/reference.md) walks through a hashlock
and a signed spending program. The [replay guide](demo/README.md)
explains how to verify the published transactions.

The [design studies](studies/README.md) compare instruction sets,
memory layouts and encodings.
