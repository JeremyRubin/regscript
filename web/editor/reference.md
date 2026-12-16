# Register Script assembly

What must a spender reveal to open this hashlock? The program asks for
seven bytes whose SHA-256 digest matches the value in its last line.
Try the word `bitcoin`, encoded as `62 69 74 63 6f 69 6e`.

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

[Run the hashlock](../playground.html?example=hashlock). Change the first
witness byte from `62` to `63` and run it again. The read still succeeds,
but the digest changes and the final comparison fails.

## Editing a program

In the playground, type a mnemonic and press Tab to accept its completion.
The editor selects the first operand hint. Type a value and press Tab to
advance. Fill any remaining underscores before running the program.

An optional opening `BUDGET` statement declares this input’s contribution
to the [shared transaction compute pool](../../register-script.md#work-accounting).

```text
BUDGET 763CU;
BANK b0 16:16;
MAIN {}
```

This input contributes 763 compute units (3,052 ticks). Omitting `BUDGET` uses the default
of 164 CU plus the physically serialized input witness length in bytes.

## Banks and shared code

Use `BANK` for an empty bank or `ARRAY` for a bank that starts full.
Declare each as `width:capacity` for fixed-width values or
`varMax:capacity` for values up to the stated width. Declare banks in consecutive order from `b0`, then shared routines in
consecutive order from `f0`. Omitting, repeating, or reordering an ID is an
error within each sequence. The final `MAIN` block is the entry point. The assembler computes the size vector and body offsets.

```text
BANK b0 1:2;
ROUTINE f0 {
  WRITE b0 r0;
}
MAIN {
  MOVE r0 b1;
  CALL f0;
  MOVE r0 b2;
  CALL f0;
  MOVE r0 b3;
  CALL f0;
  POPFRONT r1 b0;
  VERIFY_EQUAL r1 b2;
}
```

The third write evicts `01`. Popping the oldest entry returns `02` and leaves
`03` live at exit. `PUSH b0 r0;` would instead fail when the bank is full.
`POP r1 b0;` takes the newest entry, `BREAD r1 b0 2;` copies the third newest,
`BWRITE b0 2 r1;` replaces that entry without changing the count,
and `COUNT r1 b0;` writes the live count as a word.

```text
ARRAY b0 2:3;
MAIN {
  BREAD r2 b0 1; VERIFY_EQUAL r2 0x0000;
  CONST r1 0xcafe; BWRITE b0 1 r1;
  BREAD r2 b0 1; VERIFY_EQUAL r2 0xcafe;
}
```

This array starts with three live two-byte zeros. A variable-width array
starts with empty values. Both indexed operations require a live age.
Use a register destination followed by a named bank operation to place
a result in any bank. The compact result and vector operands are
`push(b0)` and `pop(b0):N`.

`CALL f0;` runs the routine once with the current registers and loop ordinal.
The caller sees register and bank writes when the routine returns.

For repeated calls carrying different arguments, `BATCH(0..=last, f0:arity, c0:bN, …)`
opens a braced block of `INVOKE fN operands…;` statements.
Each invocation writes its arguments into consecutive registers starting at `r0`,
then runs its routine with the batch visit ordinal as `i`.
Declare every invoked routine’s arity in the batch header, including zero
for a call with no arguments. The assembler checks each invocation against
that declaration. An unused routine defaults to arity zero.

Declare `ROUTINE f2 = f1;` to give the previous body a second ID.
The size field is zero, so the directory stores one body. Consecutive
aliases inherit the same body. Each ID has its own batch arity.

In the feature tour, `BATCH(0..=1, f0:1, f1:2, f2:1, c0:b2, c1:b3)` runs its list twice.
Each invocation of `f0` supplies one argument and each invocation of `f1` supplies two.
Cursor bindings start at `c0` and proceed in order. A batch using only literal
arguments can omit cursor bindings, as in `BATCH(0..=1, f0:1)`.
Each cursor remembers an **age** in its bank.
Age zero reads the newest entry. A positive delta moves toward older entries,
a negative delta moves toward newer ones, and a bare cursor reuses its age.
Reading copies the entry into an argument register. The bank keeps the entry.

With `b2` holding `03, 2a` and `b3` holding `b1, a0` (newest first),
each visit starts with both ages at zero and proceeds as follows.

| Invocation | Ages after the reads (c0, c1) | Arguments passed |
| --- | --- | --- |
| `INVOKE f0 0xab;` | 0, 0 | `r0 = ab` (literal) |
| `INVOKE f0 c0+1;` | 1, 0 | `r0 = 2a` |
| `INVOKE f1 c0 c1;` | 1, 0 | `r0 = 2a`, `r1 = b1` |
| `INVOKE f1 c0-1 c1+1;` | 0, 1 | `r0 = 03`, `r1 = a0` |
| `INVOKE f2 0xff;` | 0, 1 | `r0 = ff`; the shared body still sees `r1 = a0` |

## Operands

| Notation | Meaning |
| --- | --- |
| `r0` through `r14` | Read or write a named register. All start empty. |
| `push(b0)` | Push an instruction's result onto bank 0. |
| `b0` through `b15` | A single byte of value 0 through 15. |
| `z0` through `z15` | A string of 0 through 15 zero bytes. `z0` is empty. |
| `i` | The innermost loop's zero-based ordinal, encoded in one byte. |
| `bN[0]` through `bN[5]` | Read a recent value directly from bank 0–7. |
| `bN[i]`, `bN[oldest+i]` | Read by loop ordinal from the newest or oldest live end. |
| `pop(b0):N` | Consume the newest N entries of bank 0, in order from oldest to newest. |
| `0x…` | Literal bytes for `CONST` and `VERIFY_EQUAL`. `0x` is empty. |
| `#` | Comment through the end of the line. |

End each instruction, bank declaration and budget declaration with a semicolon.
Braces delimit blocks. Statements can share a line or span several lines.
Indentation is optional. Separate operands with whitespace or commas.
The operand position determines the meaning of a bare ID. For example,
`PUSH b0 r0;` names bank zero and register zero, while `CALL f0;` names
routine zero and `MOVE r0 b0;` copies the byte constant zero. Mnemonics and register names accept
either case. Immediate sizes and counts accept decimal or hexadecimal numbers.

## Instruction forms

In the forms below, `dst` means a register or `push(b0)`. A scalar source may
be a register, a `bN` or `zN` constant, or `i`. The assembler emits vector
counts, literal lengths and block lengths. Each byte of a vector's encoded
selector list denotes either one scalar source or a group of entries from bank 0.

| Operation | Assembly |
| --- | --- |
| Stream reads | `READ dst n`, `ARG dst` (CompactSize-prefixed bytes), `LOAD32 dst` (four little-endian bytes), `LOADCOMPACT dst` (CompactSize integer) |
| Constants, copies | `CONST dst 0x…`, `MOVE dst src` |
| Hash or concatenate a vector | `HASH dst digestBytes [segments…]`, `JOIN dst [segments…]` |
| Field extraction | `SLICE unit dst src start length [PAD resultBytes]` |
| Field composition | `JOIN_BITS dst high low shift outBytes` |
| Digit operations | `DIGITS dst src bitOffset bitWidth count`, `SUM_ABS dst src pivot outBytes` |
| Hash chain | `CHAIN dst state start end counterBytes:digestBytes [prefixSegments…]` |
| Merkle path | `PATH dst prefix index mode:depth counterBytes:digestBytes node` |
| Validation | `VERIFY src`, `VERIFY_EQUAL register src`, `VERIFY_EQUAL register 0x…` |
| Banks | `COUNT dst bank`, `BREAD dst bank age`, `BWRITE bank age src`, `PUSH bank src`, `WRITE bank src`, `POP dst bank`, `POPFRONT dst bank` |
| Comparisons and booleans | `EQUAL`, `NUMEQUAL`, `LT`, `BOOLAND`, `BOOLOR` take `dst a b`. `TRUTH` and `NOT` take `dst src`. |
| Numeric operations | `ADD dst a b`, `SUB dst a b`, `MUL lowDst highDst a b` |
| Word conversion | `UNPACK dst src format`, `PACK dst src format`, `PACKCOMPACT dst src` |
| Byte operations | `XOR`, `AND`, `OR` take `dst a b`. `SIZE`, `INVERT`, `BYTEREV` take `dst src`. |
| Double SHA-256 | `HASH256 dst src` |
| Time constraints | `TIMELOCK mode amount` with `ABS_HEIGHT`, `ABS_TIME`, `REL_BLOCKS`, or `REL_TIME512`. |
| Transaction signatures | `SIGSITE site`, `SIGSITE here [register]`, `SIGHASH dst type`, `BIP340SCHNORR dst key signature message` |
| Curve selection | `LOADCURVE secp256k1`, `LOADCURVE P-521`, or `LOADCURVE EXPLICIT p a b Gx Gy n` with six equal-width hex literals. |

The historical flat-leaf editor also recognizes `RIPEMD160`, `SHA1`, and
`HASH160`. In the current leaf (`0xda`), encountering one of their
instruction encodings during the structural scan rejects the spend.

Arithmetic operands in registers occupy eight big-endian bytes. Arithmetic
also accepts the numerical values of the byte, zero and ordinal selectors.
`LOAD32` and `LOADCOMPACT` produce words. `PACK` and `UNPACK` name the
external encoding with `scriptnum` (minimal signed Script number), `ule`
(unsigned little-endian) or `ube` (unsigned big-endian). `PACKCOMPACT`
writes CompactSize bytes to its destination.

Without `PAD`, a byte slice uses its selected length and a bit slice uses the smallest whole-byte width (at least one byte). `PAD 8` requests an eight-byte big-endian result.

`SLICE` modes are `bits`, `bytes`, `bits[i]` and `bytes[i]`. In the
indexed forms the start advances by `i × length`. For `PATH`, use
`leaf:depth` to hash the initial node, or `node:depth` to start with its
given hash. The last operand can be `witness` to read the initial node from
the stream. `SIGHASH` accepts `DEFAULT`, `ALL`, `NONE`, `SINGLE` and the
last three with `|ANYONECANPAY`.

## Control flow

```text
REPEAT(0..=34) {
  SLICE BYTES[i] r0 r12 0 1;
  READ r6 16;
  CHAIN push(b0) r6 r0 15 4:16 r11 i;
}
```

This is the Winternitz loop in the published SLH-DSA verifier. The last ordinal is inclusive, so
`REPEAT(0..=34)` runs 35 times with `i` from 0 through 34. Each iteration
reads a chain state from the witness and pushes its endpoint onto bank 0.
The body is encoded once. The outer program supplies the digit register
`r12` and the address prefix in `r11`.

Write a conditional as `IF src { ... } ELSE { ... }`. The false arm is optional. The true arm
requires the single byte `01`, the false arm the empty string. Blocks may
nest, with at most four enclosing loops and 32 enclosing conditionals.

`RAW 0x…` inserts exact program bytes for experiments with other encodings.
A reserved SUCCESS marker at an instruction boundary can authorize the
whole leaf during the structural scan, even inside an unselected branch.
The named instructions emit assigned encodings.
