# Register Script assembly

A hashlock lets someone spend a coin by revealing a value with a given
hash. This one asks for seven bytes whose SHA-256 digest matches the
value in the last line. The word `bitcoin` works. Its bytes in hexadecimal
are `62 69 74 63 6f 69 6e`.

```regscript
MAIN {
  READ r0 7;
  HASH r1 32 r0;
  VERIFY_EQUAL r1 0x6b88c087247aa2f07ee1c5956b8e1a9f4c7f892a70e324f1bb3d161e05ca107b;
}
```

1. [`READ`](../../register-script.md#op-read "Read bytes from the witness stream.") takes the next seven bytes
   from the [witness stream](../../register-script.md#entry-and-exit) and stores them in register `r0`.
2. [`HASH`](../../register-script.md#op-hash "Hash the input with SHA-256 and keep the requested number of bytes.") hashes those bytes and puts
   all 32 bytes of the digest in `r1`.
3. [`VERIFY_EQUAL`](../../register-script.md#op-verify-equal "Fail the spend if the two byte strings differ.") compares
   `r1` with the digest in the program. With `bitcoin`, the check passes
   and the stream is empty, so the program succeeds.

The Python version checks the same read length, digest, and unread bytes.

```python
from hashlib import sha256

witness = b"bitcoin"
r0, unread = witness[:7], witness[7:]
assert len(r0) == 7

r1 = sha256(r0).digest()
assert r1 == bytes.fromhex("6b88c087247aa2f07ee1c5956b8e1a9f4c7f892a70e324f1bb3d161e05ca107b")
assert not unread
```

Open the example and expand **Witness stream**. Change the first byte
from `62` to `63`, then select **Run script**. In Python, set `witness`
to `b"citcoin"` for the same change. Both versions read seven bytes and
fail the digest check.
[Run the hashlock](../playground.html?example=hashlock)

## Follow the feature tour

Open the [signed feature tour](../playground.html?example=feature-tour)
and select **Debug script**. Step through `DIGITS` to see `2a` split
into `02 0a`. The six `REDUCE` modes turn those bytes into the results
collected in `r10`. In the batch, watch `r13` grow by six bytes on
each visit. The debugger shows each cursor’s age beside its region
in **Memory**. Notice that `c1` starts the second visit at age 1.

Choose **Finish** to inspect `r14`. Routine `f3` reads the program in
two slices, starting at byte zero and at `@tail`. It hashes the complete
TapLeaf preimage. This example has no sibling leaves, so that digest
is also the root committed by the spent output. The tour compares it
to `TXGET INPUT_LEAFHASH`, loads the empty sibling path and checks the
resulting scriptPubKey with `TXGET INPUT_SCRIPT`. It also hashes six
saved tag states in two calls and checks the first 16 digest bytes with `HASH`.

The signed transaction uses a minimum block height and a relative
block delay. The comments show how the two checks would look for a
timestamp and a delay in units of 512 seconds.

## Editing a program

In the playground, type a mnemonic and press Tab to accept its completion.
The editor selects the first operand hint. Type a value and press Tab to
advance. Fill any remaining placeholders before running the program.
An underscore is a valid operand only in the index slot of `UNROLL!`.

Each input pays for its own execution. Put `BUDGET` at the start of a
program to set its absolute allowance.
[Work accounting](../../register-script.md#work-accounting)

```text
BUDGET 763CU;
EMPTY u128 m0[16];
MAIN {}
```

This input can spend 763 compute units (3,052 ticks). The default is
164 CU plus one CU per serialized witness byte. For example, a 400-byte
witness gives a default of 564 CU, so this declaration adds 199 weight
units. A smaller allowance gives no weight discount. Unused ticks expire
when this input finishes.

One dispatch costs one tick. It covers the full cost of `TXGET`, `REDUCE`,
`NOT`, `VERIFY`, `BOOLAND`, `BOOLOR`, `XOR`, `AND`, `OR`, `INVERT` and
`BYTEREV` even at 520 bytes. `EQUAL` and `VERIFY_EQUAL` also charge one
tick per eight bytes of the longer input, rounded up.
[Work accounting](../../register-script.md#work-accounting)

## Memory and shared code

A memory region holds a sequence of values. Its declaration sets
the name, type, capacity, and initial contents.

| Declaration | When `MAIN` starts |
| --- | --- |
| `EMPTY u16 m0[3];` | No live cells. Each value must be two bytes. |
| `FILL(0) u16 m1[3];` | Three live cells, each holding `0x0000`. |
| `EMPTY bytes2* m2[3];` | No live cells. Each value can be zero to two bytes. |
| `FILL(z"") bytes2* m3[3];` | Three live cells, each holding an empty byte string. |

`uN` sets the exact width in bits, from `u8` through `u4160` in steps
of eight. `bytesW*` sets a maximum width in bytes, from 1 through 520.
The number in brackets gives the capacity. `EMPTY` lets the program
append values as it runs. `FILL` makes every cell readable at entry.

Without declarations, `m0` is an empty queue for up to 1,000 values of
up to 520 bytes each. Explicit declarations replace this layout.
Declare a region explicitly to give it cursors.

Declare memory regions in order starting at `m0`, then routines
starting at `f0`. Use each ID once and keep the IDs consecutive.
Execution starts at `MAIN`. The assembler works out the encoded
sizes and offsets.
[Memory and routine rules](../../register-script.md#declared-memory-and-shared-code)

To run either memory example, paste its assembly into the playground,
select **Local test transaction**, and clear **Witness stream**.
[Open the playground](../playground.html)

### Append at capacity

For a value that fits the cell, the append instruction decides what
happens when the memory region is full.

| Instruction | With room | At capacity |
| --- | --- | --- |
| `WRITE` | Append the new entry. | Drop the oldest entry and append the new one. |
| `PUSH` | Append the new entry. | Reject the spend. |

Use `WRITE` for a rolling history and `PUSH` when the spend requires
a free slot.
[Memory instructions](../../register-script.md#memory-instructions-and-operands)

### Evict the oldest value

This program declares one memory region, `m0`. Each
[`CONST`](../../register-script.md#op-const) loads a one-byte hex literal
into `r0`. The routine appends that byte to `m0`.

```text
EMPTY u8 m0[2];
ROUTINE f0() RETURNS () {
  WRITE m0 r0;
}
MAIN {
  CONST r0 0x01;
  CALL f0 EXEC CLOBBER;
  CONST r0 0x02;
  CALL f0 EXEC CLOBBER;
  CONST r0 0x03;
  CALL f0 EXEC CLOBBER;
  POPFRONT r1 m0;
  VERIFY_EQUAL r1 0x02;
}
```

The third `WRITE` drops `0x01` to make room for `0x03`. `POPFRONT` takes
the oldest remaining byte, `0x02`, and leaves `0x03` in `m0`.

The Python example models `WRITE`. Appending to a full `deque(maxlen=2)`
drops its oldest entry. The Python function receives the byte as an
argument. The RegScript routine reads it from the caller’s `r0`.

```python
from collections import deque

m0 = deque(maxlen=2)

def f0(value):
    m0.append(value)

for r0 in (b"\x01", b"\x02", b"\x03"):
    f0(r0)

r1 = m0.popleft()
assert r1 == b"\x02"
```

Replace `WRITE m0 r0;` with `PUSH m0 r0;` to see the third call reject
the spend. In Python, model `PUSH` by raising an error when
`len(m0) == m0.maxlen`, before calling `append`.

### Replace a value by age

An entry’s **age** is the number of newer entries. Age 0 is the newest,
which `POP` removes. `BREAD r1 m0 2;` copies the third newest entry into
`r1`. `BWRITE m0 2 r1;` replaces that entry in place. `COUNT r1 m0;`
writes the number of entries into `r1` as an eight-byte word.

```text
FILL(0) u16 m0[3];
MAIN {
  BREAD r2 m0 1;
  VERIFY_EQUAL r2 0x0000;
  CONST r1 0xcafe;
  BWRITE m0 1 r1;
  BREAD r2 m0 1;
  VERIFY_EQUAL r2 0xcafe;
}
```

The region starts with three two-byte zeros. The program replaces
the middle entry. Python counts from the end with negative indices, so
age 0 is `m0[-1]` and age 1 is `m0[-2]`.

```python
m0 = [b"\x00\x00"] * 3
r2 = m0[-2]
assert r2 == b"\x00\x00"

r1 = b"\xca\xfe"
m0[-2] = r1
r2 = m0[-2]
assert r2 == b"\xca\xfe"
```

`FILL(z"")` initializes every slot of a variable-width region to
the empty byte string.
`BREAD` and `BWRITE` require an existing entry at the requested age.
To write a result to a specific region, save it in a register, then
use a memory instruction. The shorthand `push(m0)` sends a result to
`m0`, and `pop(m0):N` takes its newest `N` entries for an instruction
with a list of operands.

### Remember an age with a cursor

Declare cursors on the regions they access. Number them consecutively
from `c0` through at most `c254` across the whole program. Each cursor
starts at age zero. Cursors use none of the 520,000 bytes available
for memory slots. Initializing them costs no extra ticks. An `EMPTY`
region needs a live entry before a cursor can read or replace it.

```text
FILL(0) u8 m0[3] CURSORS(c0, c1);
ROUTINE f0() RETURNS () { BWRITE m0 c0+=1 r0; }
MAIN {
  MOVE r0 b7; CALL f0 EXEC CLOBBER;
  BREAD r1 m0 c0;
  VERIFY_EQUAL r1 b7;
  BREAD r2 m0 c1;
  VERIFY_EQUAL r2 b0;
}
```

The routine moves `c0` to age 1 **before** writing. Back in `MAIN`,
the bare `c0` reads that same cell. Cursor `c1` still names age 0.
Assignments work the same way in `BREAD`, `BWRITE` and `CALL` arguments.

| Operand | Action before access |
| --- | --- |
| `c0` | Keep the current age. |
| `c0+=2` | Move two entries toward the oldest. |
| `c0-=1` | Move one entry toward the newest. |
| `c0=0` | Set the age to zero, regardless of the previous position. |

The resulting age must name a live entry. A cursor keeps its age
across routine calls, loop iterations and batches. Appending or
removing an entry can change which value has that age.

### Call shared code

Declare each routine’s parameters starting at `r0` and list its return
registers in increasing order. A routine with no parameters uses
`EXEC`. With parameters, use `ARGS` and supply one literal or cursor
per parameter. For example, `CALL f1 ARGS c0=1 c0 CLOBBER;` reads
age 1 twice, first into `r0` and then into `r1`.

The last word of every call controls which register changes survive.

* `CLOBBER` keeps all writes, including the argument assignments.
* `RESTORE` keeps the registers listed in `RETURNS`. All other registers
  recover their values from before the arguments were assigned.
  `RETURNS ()` restores them all. Use `RESTORE` on standalone calls
  in `MAIN`. Both modes keep changes to memory and cursors.

In the feature tour, step into `CALL f4 ARGS c0 RESTORE;`. The argument
replaces `03` with `2a` in `r0`. Inside `f4`, `CALL f0 EXEC CLOBBER;`
copies that byte to `r12`. On return to main, `RETURNS (r2, r12)` keeps
the length and the byte. The caller gets `03` back in `r0`.

Routines can call earlier bodies. A call to the same body, including
an alias, or to a later body triggers `SUCCESS` during the structural
scan. The assembler rejects these calls even in unused code.
`ROUTINE f2(r0) RETURNS () = f1;` reuses the preceding body with a
different parameter list. An alias can also have its own return list.

`BATCH { … }` runs a nonempty list of `CLOBBER` calls once, in order.
It inherits the active loop ordinal. In the tour, `REPEAT(0..=1)`
runs the batch twice. Cursor `c0` reads `m2`, which holds `0x03, 0x2a` newest first.
Cursor `c1` reads `m3`, which holds `0xb1, 0xa0`. Both cursors start
the first visit at age zero.

| Call | Ages after the reads (c0, c1) | Arguments passed |
| --- | --- | --- |
| `CALL f4 ARGS 0xab CLOBBER;` | 0, 0 | `r0 = 0xab` |
| `CALL f4 ARGS c0+=1 CLOBBER;` | 1, 0 | `r0 = 0x2a` |
| `CALL f1 ARGS c0 c1 CLOBBER;` | 1, 0 | `r0 = 0x2a`, `r1 = 0xb1` |
| `CALL f1 ARGS c0-=1 c1=1 CLOBBER;` | 0, 1 | `r0 = 0x03`, `r1 = 0xa0` |
| `CALL f2 ARGS 0xff CLOBBER;` | 0, 1 | `r0 = 0xff`, with `r1` still `0xa0` |

On the second visit, `CALL f1 ARGS c0 c1 CLOBBER;` now passes `0x2a` and `0xa0`,
because `c1` kept age 1. The two visits leave the trace
`2ab103a0ffa0 2aa003a0ffa0` in `r13`.
[Batched calls](../../register-script.md#batched-calls)

## Operands

| Notation | Meaning |
| --- | --- |
| `r0` through `r14` | Read or write a named register. All start empty. |
| `push(m0)` | Append an instruction's result to `m0`. |
| `mN` as a region ID | The memory region declared with that ID. |
| `cN` | A cursor bound to a region by its `CURSORS(...)` declaration. |
| `b0` through `b15` in a scalar-source position | A single byte of value 0 through 15. |
| `z""` | The empty byte string. |
| `z2` through `z8`, `z12`, `z16`, `z24`, `z32`, `z48`, `z64`, `z128`, `z256` | The indicated number of zero bytes. Use `b0` for one zero byte. |
| `i` | The innermost loop's zero-based ordinal, encoded in one byte. |
| `mN[A]` | Read age `A` from region `mN`. Choose `N` from 0–7 and `A` from 0–5. Age 0 is the newest. |
| `mN[i]`, `mN[oldest+i]` | In memory regions 0–7, read `i` positions from the newest or oldest live entry, respectively. |
| `pop(m0):N` | Consume the newest `N` entries from `m0`, in order from oldest to newest. |
| `0x…` | Literal bytes for `CONST`, `DATA!` and `VERIFY_EQUAL`. `0x` is empty. |
| `#` | Comment through the end of the line. |

Use `BREAD` for a higher region number or an older entry. For
example, `BREAD r1 m0 7;` copies the eighth-newest entry in `m0`
if it holds that many.
[Memory instructions](../../register-script.md#memory-instructions-and-operands)

The circular layout makes `pop(m0):N` cheap. The interpreter lowers
the live count once and passes a view of each selected entry to the
instruction. The remaining entries stay in place. The work charge counts
the selected entries and the operations the instruction performs on them.
[Vector work charges](../../register-script.md#work-accounting)

End each instruction, memory declaration and budget declaration with a semicolon.
Braces delimit blocks. Statements can share a line or span several lines.
Indentation is optional. Separate operands with whitespace or commas.
`PUSH m0 r0;` appends to memory region zero. `MOVE r0 b0;` copies the
byte `0x00` to register zero. `MOVE` spells an unframed `JOIN` with
one scalar source and costs one tick. A framed source or a group of
popped values pays the usual traversal and output charges.

The ten [grouped ALU](../../register-script.md#grouped-alu) operations
occupy three bytes each. Disassembly may swap the operands of a
symmetric operation or simplify equivalent literal values. It preserves
operand order for `SUB` and `LT` and all byte-string widths for `AND`,
`OR`, `XOR` and `EQUAL`.

`CALL f0 EXEC CLOBBER;` names routine zero. Mnemonics and register names
accept either case. Immediate sizes and counts accept decimal or hex.

### Byte literals

Where an operand takes literal bytes, the playground also accepts
these typed spellings. Each expands to the same bytes as its hex form.

| Source | Bytes | Example |
| --- | --- | --- |
| `u64le(121000000)` | `0x4050360700000000` | [Check the sum of the first 11,000 odd numbers](../playground.html?example=unroll) |
| `u64be(121000000)` | `0x0000000007365040` | Encode an eight-byte big-endian field |
| `ascii("RS/role/v1")` | `0x52532f726f6c652f7631` | [Label a signature message](../playground.html?example=signature-labels) |

Use `u64le` for RegScript words. It writes the least significant byte
first. `u64be` writes the most significant byte first. Both take an
unsigned 64-bit integer in decimal or hex. `ascii` takes printable
ASCII on one line and adds no terminator. Use `\"` for a quote and
`\\` for a backslash. Inside the quotes, spaces, `#`, commas, braces
and semicolons are literal characters. For other bytes use hex.
Disassembly keeps hex because the bytes carry no type information.

## Instruction forms

In the forms below, `reg` means a named register and `dst` accepts
either a register or `push(m0)`. A scalar source can be a register,
a `bN` or `zN` constant, `z""`, `i` or an inline memory read. The
assembler emits vector counts, literal lengths and block lengths.
Each vector selector denotes one scalar source or a group of entries
from memory region 0.

The assembler chooses the shortest assigned encoding. For example,
`BYTEREV r2 r1;` occupies two bytes. Replacing `r1` with `z8` adds a
selector byte. A zero-offset `DIGITS` on a register and a broadcast
`REDUCE L1` with a literal from 0 through 31 each take three bytes.
For up to six prefix selectors, `CHAIN` stores the count in the state
byte when the state comes from a register or the witness. In `PATH`, a register
index and a register or witness node share one byte.
[Instruction byte layouts](../../register-script.md#instruction-byte-layouts)

| Operation | Assembly |
| --- | --- |
| Stream reads | `READ dst n`, `ARG dst` (CompactSize-prefixed bytes), `LOAD32 dst` (four little-endian bytes), `LOADCOMPACT dst` (CompactSize integer) |
| Constants, copies | `CONST dst 0x… [AS @name]`, `MOVE dst src`, `SPECSTR dst id` |
| Hash or concatenate a vector | `HASH dst digestBytes [segments…]`, `JOIN dst [FRAMED] [segments…]` |
| Field extraction | `SLICE unit dst src start length [PAD resultBytes]`. Load a memory source into a register with `BREAD` first. |
| Field composition | `JOIN_BITS dst high low shift outBytes` with a shift of 0–64 bits and an output of 1–8 bytes. |
| Digit operations | `DIGITS dst src bitOffset bitWidth count` |
| Byte reductions | `REDUCE mode dst lhs rhs outBytes` with `L1`, `L0`, `L2SQ`, `LINF`, `DOT` or `HAMMING`. Supply an equal-length source or a numeric byte to repeat. Results use little-endian order. |
| Hash chain | `CHAIN dst state start end counterBytes:digestBytes [prefixSegments…]` |
| Merkle path | `PATH dst prefix index mode:depth counterBytes:digestBytes node` |
| Validation | `VERIFY src`, `VERIFY_EQUAL reg src`, `VERIFY_EQUAL reg 0x…` |
| Memory | `COUNT reg region`, `BREAD reg region age`, `BWRITE region age reg`, `PUSH region reg`, `PUSHFRONT region reg`, `WRITE region reg`, `POP reg region`, `POPFRONT reg region` |
| Comparisons and booleans | `EQUAL`, `NUMEQUAL`, `LT`, `BOOLAND`, `BOOLOR` take `dst a b`. `NOT` takes `dst src`. |
| Numeric operations | `ADD dst a b`, `SUB dst a b`, `MUL lowDst highDst a b`, `MULADD lowDst highDst a b c d`, `ACC lowReg highReg a b` |
| Word conversion | `UNPACK dst src format`, `PACK dst src format`, `PACKCOMPACT dst src` |
| Byte operations | `XOR`, `AND`, `OR` take `dst a b`. `SIZE`, `INVERT`, `BYTEREV` take `dst src`. |
| Program reads | `SIZE dst PROGRAM`, `SLICE BYTES dst PROGRAM start length`, `SLICE BYTES dst PROGRAM @name[lo..hi]` |
| Time constraints | `TIMELOCK mode amount` with `ABS_HEIGHT`, `ABS_TIME`, `REL_BLOCKS` or `REL_TIME512`. Use a scalar Script number, as in `TIMELOCK REL_BLOCKS b2;`. |
| Transaction signatures | `SIGHASH dst type` (name, number or one-byte register, optional `CODEPOSITION` suffix), `BIP340SCHNORRVERIFY expected key signature message` |
| Curve selection | `LOADCURVE secp256k1`, `LOADCURVE P-521`, or `LOADCURVE EXPLICIT p a b Gx Gy n` with six equal-width hex literals. |

See also [transaction fields and hashing](#transaction-fields-and-hashing).
The editor rejects the separate legacy-hash mnemonics
`RIPEMD160`, `SHA1` and `HASH160`. Their proposed soft fork assigns
`bD 10` to `RIPEMD160` and `bD 0d` to `SHA1`, where `D` is the
destination nibble. It composes HASH160 from `HASH` with a 32-byte
output followed by `RIPEMD160`. The header `bD 0f` remains unassigned.
All three two-byte headers are `SUCCESS` markers in the base leaf.
The historical RIPEMD-160 header `bD 0c` now selects `MULADD`.
[Scan rules](../../register-script.md#scan-for-success) ·
[Proposed legacy hash extension](../../register-script-legacy-hashes.md)

`BIP340SCHNORRVERIFY 1 r0 r1 r2;` requires a valid signature. Use
`0` to require a well-framed invalid signature or `r0` through `r13`
to compare with the exact eight-byte word `0` or `1` already in that
register. The check leaves the registers unchanged. It takes three bytes
when the key, signature and message all come from registers and five
bytes otherwise. To commit to the position of a digest instruction,
write `SIGHASH r2 DEFAULT|CODEPOSITION;`.

Arithmetic operands in registers occupy eight little-endian bytes. Arithmetic
also accepts the numerical values of the byte, zero and ordinal selectors.
`LOAD32` and `LOADCOMPACT` produce words. `PACK` and `UNPACK` name the
external encoding with `scriptnum` (minimal signed Script number), `ule`
(unsigned little-endian) or `ube` (unsigned big-endian). With `scriptnum`,
the word uses two's complement. For example, `SUB r0 b0 b1; PACK r1 r0 scriptnum;`
packs the all-ones word as `81` (−1). `PACKCOMPACT` writes CompactSize
bytes to its destination.

`SPECSTR` IDs 0–6 load [32-byte constants](../../register-script.md#instructions).
The names `TapLeaf`, `TapBranch`, `TapSighash`, `TapTweak`,
`BIP0340/challenge` and `RegisterScript/BIP340SCHNORR/expand` select
tag digests. `SLH128sPurePrefix` supplies the literal prefix for pure
SLH-DSA. IDs 16–22 load [40-byte SHA-256 starting states](../../register-script-introspection.md#initial-and-tagged-states).
IDs 7 and 23 trigger `SUCCESS` during the scan. The other numeric IDs
outside the assigned ranges have no encoding.

### Transaction fields and hashing

Use [transaction fields and streaming SHA-256](../../register-script-introspection.md)
to inspect inputs and outputs, fold script paths and hash fields across
multiple instructions.

| Operation | Assembly |
| --- | --- |
| Transaction reads | `TXGET dst field [index]` reads one [transaction field](../../register-script-introspection.md#indexed-transaction-fields). Input and output indices start at zero. Amounts are eight-byte little-endian words ready for arithmetic. |
| Load siblings | `LOADPATH bank index` replaces all entries in a fixed-width `u256` bank of at least 128 slots. `COUNT` then gives the depth. |
| Fold siblings | `PATH TAPBRANCH reg node bank count` consumes the oldest `count` hashes in order, up to 128. A count of zero copies the 32-byte node. |
| Discard entries | `TRIM bank front back` drops entries from the oldest and newest ends. Two zero counts leave the bank unchanged. `TRIM bank ALL` empties it. |
| SHA-256 | `SHA256STREAM UPDATE dst state [FRAMED] [segments…]` saves the next state. `SHA256STREAM FINALIZE dst digestBytes state [FRAMED] [segments…]` returns the first 1–32 digest bytes. |

The browser host exposes one authenticated P2MR input and all the
outputs in the current example. In [Signed fee limit](https://jeremyrubin.github.io/regscript/playground.html?example=fee-limit),
`TXGET r0 SPENDING_TOTAL;` reads the sum of all input amounts and
`TXGET r1 TX_FEE;` reads the transaction fee. Neither takes an index.
Step through the multiplication and comparison to see the program
accept exactly 1,000 satoshis in fees on a 100,000-satoshi input.

To try the path example below, select **Local test transaction**
and clear **Witness stream**. Step over `LOADPATH`
to see one sibling in memory. The fold consumes it and leaves the
root in `r2`. The last check compares the reconstructed P2MR output
script with the spent coin.

```text
EMPTY u256 m0[128];
MAIN {
  TXGET r0 INPUT_LEAFHASH b0;
  LOADPATH m0 b0;
  COUNT r1 m0;
  PATH TAPBRANCH r2 r0 m0 r1;
  CONST r3 0x5220;
  JOIN r3 r3 r2;
  TXGET r4 INPUT_SCRIPT b0;
  VERIFY_EQUAL r3 r4;
}
```

Start a SHA-256 stream with `IV` (the literal `z""`) or supply a
[40–103 byte saved state](../../register-script-introspection.md#state-encoding).
An empty register fails. To select the starting state programmatically,
use `SPECSTR r0 SHA256IV;` or a tag such as `SPECSTR r0 TapLeafMidstate;`.
Authenticate a witness-supplied state and its byte count before trusting
the digest. Each call accepts up to 64 expanded segments of up to 520 bytes
each. The stream can span any number of funded calls subject to the
SHA-256 length limit of fewer than 2⁶¹ bytes. The editor disassembles
raw `SHA256STREAM FINALIZE dst digestBytes IV` as `HASH dst digestBytes`.

Use `FRAMED` to distinguish fields of varying lengths. Each expanded
segment gets an eight-byte little-endian byte length, including every
entry from a pop group. Empty segments get a zero length. The saved
state and the vector itself receive no prefix. The lengths count toward
the 520-byte result limit for `JOIN` and the compression work for SHA-256.

```text
MAIN {
  CONST r0 ascii("ab");
  CONST r1 ascii("c");
  SHA256STREAM UPDATE r2 IV FRAMED r0;
  SHA256STREAM FINALIZE r3 16 r2 FRAMED r1;
  JOIN r4 FRAMED r0 r1;
  HASH r5 16 r4;
  VERIFY_EQUAL r3 r5;
}
```

### Assembler directives

A trailing `!` tells the assembler to name, generate or check program bytes.
The verifier sees only the resulting bytes. Instructions such as
`REPEAT` and declarations such as `BUDGET`, `EMPTY`, `FILL` and
`ROUTINE` keep their plain names. Use `#` for comments.

| Directive | What the assembler does |
| --- | --- |
| `CODEBLOCK! @name { … }` | Name the encoded bytes of complete statements. |
| `DATA! @name 0x…;` | Embed literal bytes in a skipped `CONST`. |
| `DEADCODE! @name { … }` | Assemble the statements and embed the result as a `DATA!` payload. |
| `UNROLL! r0 IN 0..12 STEP 3 { … }` | [Load `r0` and repeat the body](#unroll-a-range-at-assembly-time) for 0, 3, 6 and 9. |
| `ASSERT! @check.length == 5;` | [Check the final layout](#check-the-final-layout) without emitting bytes. |
| `RAW! 0x…;` | [Insert the supplied bytes](#raw-bytes) directly. |

The first three directives are part of the
[RegScript assembly grammar](../../register-script.md#assembly).
`UNROLL!`, `ASSERT!` and `RAW!` are playground extensions.

### Check the final layout

In [Build the successor](../playground.html?example=deadcode-switch),
the byte `05` in a replacement header gives the size of the new
`ELSE` arm. Its contents come from `@check`. Change the length of that
block and the assembler will flag the stale size on the assertion line.

```text
ASSERT! @check.length == 5;
CONST r3 0x532002052000;
```

`ASSERT!` compares a layout property to a nonnegative decimal or hex
integer with `==`, `!=`, `<`, `<=`, `>` or `>=`. It runs once after all
copies, offsets and instruction widths are final. A label has `.start`,
`.end` (exclusive), `.length` and `.pages`. The whole decoded program,
including the directory, has `PROGRAM.length` and `PROGRAM.pages`.

Use `ASSERT! PROGRAM.length <= 131072;` to stay within the resident
limit. For larger programs, `ASSERT! @hot.pages == 1;` checks that
a nonempty block stays on one 2,048-byte page. A span ending exactly
at a page boundary does not touch the next page. An empty span
touches zero pages. Page counts alone cannot establish a
[valid schedule](../../demo/README.md#check-a-source-file-and-choose-a-repack).

Keep the source. Assertions emit no bytes, cost no ticks and cannot
be recovered from bytecode. Use `VERIFY` for a check at execution time.

### Inspect a ZSTD-P2 schedule

**Run script** checks one spend using the decoded program. **Scheduling**
asks whether every successful spend could share one replacement tape
with the chosen Zstd matches. A program up to 128 KiB fits in 64 slots
without any replacements. After that, each arriving 2 KiB page needs a
slot whose previous contents are no longer needed.

Start with [Free one slot](../playground.html?example=p2-split#scheduling).
Pages start at zero, so page 64 is the first one that needs to replace
an older page. The grid shows the buffer just before it loads. Each
number identifies the page in that slot. Faded pages can go. Select
page 63 to see why a single byte keeps it in memory.

Choose **Preview a code change**. The editor opens a read-only tab and
selects the two calls that replace the batch. Choose **Compare schedules**
to see how page 64 can replace page 63. Switch between **Original** and
**Preview** to compare the same step. Choose **View page lifetimes** to follow the
program from left to right. Count the rows crossing the dashed line.
Each needs one slot, including the incoming page. A page used by both
execution and Zstd counts once.

| Example | GoodSchedule | What to look for |
| --- | --- | --- |
| [Sweep forward](../playground.html?example=p2-forward#scheduling) | Yes | The loop stays on page 0 while the data moves past it. |
| [A branch that cannot run](../playground.html?example=p2-uncertain#scheduling) | Uncertain | The analyzer includes a call that a successful spend skips. |
| [Free one slot](../playground.html?example=p2-split#scheduling) | No | Page 63 holds the batch terminator. Split the calls to release it. |
| [Four bytes pin a page](../playground.html?example=p2-matches#scheduling) | No | Zstd copies `PAGE` from page 63 to build `PAGE!` on page 64. That copy keeps the last slot occupied. |

In **Four bytes pin a page**, select **Preview an alternative**. Both
encodings use stock Zstd at level 20 with the same 16 KiB match window.
The preview sets `minMatch` to 6. In this example that avoids the
four-byte copy while keeping useful copies from page 62.
The same 64 slots now cover all 128 pages. The original candidate
cannot be scheduled. The preview is a usable witness item for the
same leaf. Other programs can still need page-local compression,
which can cost more bytes.

The examples use stock Zstd blocks and, for **No**, reads from successful
raw spends checked when building the site. Changing the program bytes
switches to a greedy browser encoder and discards those replay results.
The decoder checks the new match dependencies. A possible execution
conflict alone gives **Uncertain**.

**Run preview** tests the decoded program with your current witness
in a local transaction. **Back to original** restores the draft view.
Your original source and transaction settings stay intact. Downloads
are optional.

- **Rewritten source (`.asm`)** changes the program. Review the
  spending policy and signatures before funding a new
  leaf. Recheck source assertions, which disassembly cannot recover.
- **Encoded program (`.zstd-p2`)** keeps the same program and leaf.
  The editor shows the original assembly and selects the source for
  a page Zstd can release earlier. **Show hex** reveals the encoded
  item. **Copy** copies the visible text. **Save binary** always
  writes the encoded bytes.
  A witness builder can use this binary file as the program item,
  including its selector and tape. Supply the other witness items
  separately. The assembly stays the same.

See the
[command-line checker](../../demo/README.md#check-a-source-file-and-choose-a-repack)
to repeat the analysis with the stock encoder.

### Program labels and embedded bytes

Use `AS @name` to name a literal payload or
[`CODEBLOCK!`](../../register-script.md#op-codeblock "Name the program bytes of the enclosed statements.")
to name a run of complete statements. Labels are case-sensitive and
take no space in the program. In this example,
[`IF`](../../register-script.md#op-if "Execute the body when the condition is nonzero.")
skips the block, yet
[`SLICE`](../../register-script.md#op-slice "Copy bytes from the decoded program.")
can still read its bytes.

```regscript
MAIN {
  IF z"" {
    CODEBLOCK! @data { CONST r0 0x616263 AS @text; }
  }
  SLICE BYTES r1 PROGRAM @text;
  SLICE BYTES r2 PROGRAM @data[..2];
  VERIFY_EQUAL r1 0x616263;
  VERIFY_EQUAL r2 0x2003;
}
```

Here `@text` selects the three literal bytes. `@data[..2]` selects
the instruction header and length. You can nest code blocks and read
overlapping parts of them. `@data[1..3]` starts at byte 1 and ends before
byte 3. Each read must fit in 1–520 bytes. For a 700-byte block,
use `@body[..520]` and `@body[520..]`.

In the two-operand form, use `@name.start`, `@name.end` (exclusive)
or `@name.length` for either number. The assembler calculates the final
values across routines and main. The bytes store just the offset and
length. Disassembly generates names such as `@label_1` for literal
payloads or groups of statements. A read that starts inside an
instruction can use a relative range within the block. Directory
reads and slices spanning bodies stay numeric, as do any references
whose generated labels would change the program bytes.

Use [`DATA!`](../../register-script.md#embedding-data) to embed bytes
that may have no meaning as instructions in the current program.
`DATA! @part 0x21012a;` expands to
`IF z"" { CONST r0 0x21012a AS @part; }`. Only the three payload
bytes belong to `@part`. A skipped literal can exceed 520 bytes.
Executing a `CONST` that large fails.

When you know the instructions you want to embed, write
`DEADCODE! @part { CONST r1 0x2a; }` for the same bytes. The assembler
checks the body using the surrounding declarations. The scan skips it
along with the rest of the literal payload. A disassembler sees only
the bytes and prints `DATA!` with a generated name.

In the playground, expand **View embedded bytes as code** below the
editor. It shows a possible `DEADCODE!` spelling only when the
instructions reassemble to exactly the same bytes in this context.
The preview leaves the source, witness and execution unchanged.

### Try a second witness check

Both programs below start by reading and checking `aa`. Compare
their **Bytecode** tabs. Each program is 17 bytes long, and the
last five bytes encode `READ r1 1; VERIFY_EQUAL r1 0xbb;`.

| Playground example | Six bytes before the check | Last five bytes | Required witness |
| --- | --- | --- | --- |
| [1. Store the check](../playground.html?example=deadcode) | `53 20 07 00 20 05` | `01 01 c1 81 bb` | `aa` |
| [2. Activate the check](../playground.html?example=deadcode-active) | `53 20 02 05 20 00` | `01 01 c1 81 bb` | `aabb` |

The first program skips a seven-byte `CONST` containing the check.
Appending `bb` to the witness leaves one byte unread and fails.
The second program skips a two-byte empty `CONST` and runs the
five-byte `ELSE` arm. Removing `bb` makes its second read fail.

In [3. Build the successor](../playground.html?example=deadcode-switch),
step past `JOIN` in the debugger. Register `r5` now holds the second
program, assembled from the original prefix, a replacement header and
the five bytes at `@check`. The running program stays unchanged.
In [4. Read opaque bytes](../playground.html?example=data-opaque),
`SLICE` copies `f0 52 11` into `r1`. The scan skips the literal, so
`f0` never signals `SUCCESS`.

In [5. Toggle a scanned branch](../playground.html?example=deadcode-scanned),
the same check sits inside an ordinary `IF`. Change `IF z""` to `IF b1`
and set the witness to `aabb`. Only the selector byte changes, from
`20` to `11`. Both arms are always scanned.
For a `DATA!` or `DEADCODE!` payload, changing the selector alone would
execute the `CONST`. The second example changes the lengths instead.

For any payload size, check the width of the original true arm's
CompactSize length. For widths of 1, 3 or 5 bytes, give the skipped
`CONST` in the successor 0, 2 or 4 payload bytes, respectively.
This keeps the first byte of the new `ELSE` arm at the original
offset without executing any padding. Check the successor for
[`SUCCESS` markers](../../register-script.md#scan-for-success) when
its scan can interpret the payload as instructions.

In [6. Quine: recreate the output](../playground.html?example=quine),
`CODEBLOCK! @quine` spans all of `MAIN`. The slice starts at byte zero
and ends at `@quine.end`, so `r8` receives the complete authenticated
program, including the `SLICE` instruction itself. `SPECSTR TapLeaf`
helps hash those bytes into the leaf committed by a depth-zero P2MR
output. The output carries the leaf hash; its next spend reveals the
same program. The program deducts a fixed 1,000-sat fee and reconstructs
`SIGHASH DEFAULT` to require that the only output pays the remainder to
the same P2MR script. Anyone can advance this coin, deducting the fee
each time; the example has no authorization or withdrawal path. Select
**Finish** to see the program bytes in `r8`.

The [vault successor example](../playground.html?example=introspection-vault-quine)
uses the same program reads to build a delayed withdrawal leaf from
instructions that the trigger executes and others stored in `DEADCODE!`.

### Slice widths, paths and signature hashes

Without `PAD`, a byte slice uses its selected length and a bit slice uses the smallest whole-byte width (at least one byte). `PAD 8` requests an eight-byte big-endian result. To use a big-endian
field of up to eight bytes in arithmetic, slice it at its original width
and decode it with `UNPACK dst src ube;`.

`SLICE` modes are `bits`, `bytes`, `bits[i]` and `bytes[i]`. In the
indexed forms the start advances by `i × length`. For `PATH`, use
`leaf:depth` to hash the initial node, or `node:depth` to start with its
given hash. The last operand can be `witness` to read the initial node from
the stream. `SIGHASH` accepts `DEFAULT`, `ALL`, `NONE`, `SINGLE` and the
last three with `|ANYONECANPAY`. An assigned hash type can also be
written as a decimal or hexadecimal number (`1` or `0x01` for `ALL`)
or read from a register holding one byte. The program must enforce
any restrictions on a witness-supplied type.

Append `|CODEPOSITION` to any form to commit to the byte offset of
this instruction in the decoded program, including the directory.
For example, `SIGHASH r2 r2|CODEPOSITION;` reads the type before
overwriting `r2` with the digest. Repeats and calls reuse the offset.
Without the suffix, the position is `0xffffffff`. To distinguish uses
of a shared routine, see [Separating signature messages](../../register-script.md#separating-signature-messages).

## Control flow

```text
REPEAT(0..=34) {
  CHAIN push(m0) witness r12[i] 15 4:16 r14 b0 r10 z3 i;
}
```

This is the Winternitz loop in the published SLH-DSA verifier. The last ordinal is inclusive, so
`REPEAT(0..=34)` runs 35 times with `i` from 0 through 34. Each iteration
reads a chain state from the witness and pushes its endpoint onto memory region 0.
The body is encoded once. The outer program supplies the digits in
`r12`, the padded seed, layer and tree in `r14`, and the leaf index in
`r10`. The final `i` identifies the chain within the leaf.

The `witness` state consumes exactly `digestBytes` bytes, even when
the start equals the end and the chain runs zero rounds. In the start
position, `r12[i]` selects one byte at the innermost loop ordinal.
An absent ordinal or an out-of-range index fails.

Write a conditional as `IF src { ... } ELSE { ... }`. The false arm is optional. Any nonzero word selects
the true arm. Register and memory word operands must be exactly eight
bytes. Arithmetic and `LT` use unsigned 64-bit words. Predicates return
eight-byte little-endian zero or one. Byte tests such as `VERIFY` accept any string
containing a nonzero byte, including `80`. Blocks may
nest, with at most four enclosing loops and 32 enclosing conditionals.

### Unroll a range at assembly time

[Run 11,000 additions](../playground.html?example=unroll) in the playground.
The first 11,000 odd numbers add up to 121,000,000. Select **Debug script**
to see the generated `CONST` on the highlighted `UNROLL!` line. Watch
`r0` take the values 1, 3, 5 and so on. Choose **Finish** to check
the sum in `r1`.

```text
MAIN {
  ADD r1 b0 b0;
  UNROLL! r0 IN 1..22000 STEP 2 {
    ADD r1 r1 r0;
  }
  VERIFY_EQUAL r1 u64le(121000000);
}
```

`UNROLL!` is an assembler directive. It emits one copy of the body per
value, starting at the lower bound and stopping **before** the upper
bound. The range must be nonempty. `STEP` defaults to one and must be
positive. Each value must fit an unsigned 64-bit word.

The first copy starts with `CONST r0 0x0100000000000000;` and the
second starts with `CONST r0 0x0300000000000000;`. The body may
overwrite `r0`. After the final copy the register keeps whatever
the last body left in it. An enclosing `REPEAT` still supplies `i`.
Define labels outside `UNROLL!` so each names a unique byte range.

Use `_` in place of the register to emit only the body. For example,
`UNROLL! _ IN 0..32 STEP 1 { HASH r0 32 r0; }` writes 32 hashes
in sequence. Each hash reads the preceding result. The body must
emit at least one byte. No register is initialized by the directive.

In the addition example each copy costs ten bytes for `CONST` and three for `ADD`. With
the directory, initial zero and final check the program is 143,014
bytes. Open **Bytecode** to see the expansion. Each instruction has
its own work charge and byte position, including for `CODEPOSITION`.
[Save the assembly and check its P2 schedule](../../demo/README.md#check-a-source-file-and-choose-a-repack).

The disassembler looks for at least three equally spaced word loads
into the same register with identical bodies. It uses the smallest
exclusive end that describes those values. It also folds three or
more identical consecutive instructions into `UNROLL! _ IN 0..N`.
It keeps the shorthand
only if reassembly reproduces every byte. Ambiguous patterns can
stay expanded.

### Raw bytes

The playground provides `RAW! 0x…;` as a tool outside the RegScript
grammar. It can insert a fragment or supply a whole encoded program.
A reserved SUCCESS marker at an instruction boundary can authorize the
whole leaf during the structural scan, even inside an unselected branch.
The assembler checks the final bytes, including `RAW!` fragments, and
rejects scan failures and `SUCCESS` markers. It also rejects some
encodings that pass the scan, such as an invalid scalar selector in
a skipped branch. To inspect the effect of a marker, run an unedited
example from **Structural scan vectors**. The playground runs those
examples directly from their published bytes.
