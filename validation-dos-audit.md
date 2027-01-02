# Worst-case validation cost of the P2MR suite

The current RegScript rules limit a block to **16,000,000 execution
ticks**, even when transactions mix leaf types or a witness fails late
in verification. That limit bounds the work of the interpreter. This
audit also counts work outside it, including authentication, transaction
hashing, and decompression. Relay limits govern how often a peer can
submit candidates for validation.

Each RegScript input gets four ticks per CU. Its allowance is `164 + W`
by default, where `W` is the serialized witness size. An authenticated
header can set a different absolute amount. The block counts the larger
of the allowance and physical weight for that input, plus all remaining
physical weight. A mixed transaction cannot reuse weight that already
pays for Tapscript, and unused ticks expire at input exit.
[Release work accounting](register-script.md#work-accounting)

The verifier charges `ceil(D/8)` ticks before running a program of `D`
decoded bytes. It then charges for each executed instruction, including
instructions in loops and shared routines. Explicit hash instructions
can process at most 85 logical SHA-256 compression blocks per 86 ticks.
An empty-prefix [`CHAIN`](studies/normalized-ops/executed-work.md#what-can-be-maximized-exactly)
can reach this rate with 255 rounds for 258 ticks. A block can therefore
fund at most **15,813,953** such blocks. The audit counts authentication,
transaction hashing and curve work separately.

For `SHA256STREAM`, let `m` count expanded segments and `u = ceil(m/8)`.
Each segment contributes at most 520 bytes plus eight for framing. With
up to 63 pending bytes and nine bytes for the padding marker and length,
the call processes at most `ceil((528m + 72)/64) ≤ 66u + 2` blocks.
Dispatch and segment charges add at least `1 + 2u` ticks beyond the
blocks, keeping the rate below 85/86. `PATH TAPBRANCH` charges four ticks
per parent for three logical blocks, including the saved tag block.

Compact Zstd limits each decoded program to 4,000,000 bytes and 16 times the
size of its serialized witness. Across a block, at most 64 MB can be
decoded in one pass. A verifier can keep one program in memory while its
loops and calls return to earlier instructions.
[Executed-work bounds](studies/normalized-ops/executed-work.md#what-can-be-maximized-exactly) ·
[Program transport](p2mr-program-compression.md)

**Full-width reductions share the same limit.** Each `REDUCE` can
process 520 byte pairs for one dispatch tick, including when both
operands come from memory. Let `R` count reductions, `S` count named
secp256k1 checks, and `H` count logical SHA-256 blocks in `SHA256STREAM`
(including `HASH`), `CHAIN` and both forms of `PATH`. The
[tariff](register-script.md#work-accounting) implies

```text
R + 200 × S + ceil(86 × H / 85) ≤ 16,000,000 ticks
```

At most 8.32 billion byte pairs can reach `REDUCE` in a block. With
40,000 named secp256k1 checks that ceiling falls to 4.16 billion pairs,
before entry, loop and other charges. These are logical pairs. Reusing
hot registers and reading different memory slots can cost different
amounts of time. The [resident timings](studies/arithmetic/reduce.md#resident-verifier-timings)
show how much vector support can change time per tick.

The comparisons and signed measurements below use the earlier scalar
leaf (`0xe8`), which budgeted each input separately. The slowest median
among the near-full-block workloads was 1.25 s on the tested Apple M4.
The current leaf (`0xda`) uses SHA-256 for its hash instructions. The
earlier digest timings also inform the separate legacy hash proposal.
[Historical pricing measurements](studies/pricing/README.md) ·
[Legacy hash proposal](register-script-legacy-hashes.md)

## Worst case against deployed tapscript

Each column gives a whole 4,000,000-WU block to arbitrary programs of
that type. The two middle columns cover the earlier stack Script design
for comparison. The rightmost column gives the scalar verifier at
`1ea8cad5`. One interpreter executes both spending policy and
signature-verification instructions. It first scans the committed bytes
for `SUCCESS`. During execution it charges each loop iteration and takes
only the selected arm of a conditional.
[Block weight](https://bips.dev/141/#block-size) ·
[Exact register program](slh-dsa-sha2-128s-script.md#script)

| Per-block resource | Deployed P2TR tapscript | Compressed stack Script alone | Compressed stack Script with shared tariff and new opcodes | Scalar register leaf, `0xe8` |
| --- | ---: | ---: | ---: | ---: |
| Decoded stack opcode positions or dynamic register dispatches | <4M positions | <4M positions | <4M positions | ≤16,000,000 dispatches, including repeated bodies |
| Explicit primitive hash compression blocks | ≤40M, loose | ≤40M, loose | <4M, shared with other charged work | ≤16,000,000 charged blocks across SHA-256, SHA-1 and RIPEMD-160 with `CHAIN` prefix reuse |
| Nonempty secp256k1 signature checks or debits | <80,000 | <80,000 | <80,000, shared | ≤80,000, shared |
| Standalone transaction-sighash requests | 0 | 0 | <160,000 | ≤615,384, shared |
| Deep stack reordering | Up to 1,000 slots per reorder | Same | Same | Endpoint removal and indexed replacement each touch one memory slot |
| Full 64 × 64-bit integer products | — | — | — | ≤8,000,000 products, shared with other charged work |
| Script bytes | <4 MB physical | ≤8 MB expanded, plus preflight | Same | <4 MB physical, one structural scan, loop bodies revisited during execution |

The hash row counts 64-byte blocks for explicit hash operations. The
register column charges for complete common prefix blocks once per nonempty
`CHAIN`. A validator that hashes each prefix from scratch can perform
more compressions. Signature challenges, transaction sighashes and
commitment processing are accounted for separately. P-521 and explicit
domains have their own per-check bounds. MB denotes decimal bytes.
The maxima in a column compete for the same block weight.
[Curve limits](#block-limits-and-pricing) ·
[BIP 342 resource limits](https://bips.dev/342/#resource-limits) ·
[Shared tariff](studies/resource-accounting.md#one-work-counter-per-input) ·
[Register instruction costs](demo/register_vm.py) · [Policy value costs](demo/register_policy.py)

On a 32-byte value the deployed one-byte double-SHA-256 opcode performs
two compressions and returns another 32-byte value. This yields close to
**eight million explicit SHA-256 compressions** at block scale after
fixed framing. The register ceiling of 16,000,000 counts funded units.
Dispatch and setup consume some of those ticks and reduce the units
available for hashing. The 40M tapscript ceiling assumes the
maximum operand size at each position. These figures alone give no
worst-case time ratio. [Bitcoin Core double SHA-256](https://github.com/bitcoin/bitcoin/blob/master/src/hash.h#L28) ·
[Tapscript Script size and opcode rules](https://bips.dev/342/#resource-limits)

The standalone stack codec changes **what a witness byte can fund**.
An argument or annex byte can fund a decoded opcode position while still
carrying its data. In ordinary tapscript the position itself occupies
physical Script space. Thus the matching position, signature and ordinary
hash ceilings leave room for differences in the mix a block can actually
execute. The codec also preflights the encoded bytes and can emit twice
the physical witness size. The shared tariff bounds new variable-cost
opcodes, but many inherited stack operations only consume a position.
A scalar register instruction, in turn, can process multiple segments
or hash rounds whose work is charged separately. Equal position counts
alone give no CPU-time ratio. [Compression limits](studies/compressed-tapleaf.md#resource-bounds) ·
[Indexed hash debits](demo/indexed_hash.py)

**The published tapscript timing baseline varies by CPU.** The October
2026 seven-machine varops dataset reports the slowest of a panel of
existing `0xc0` workloads at full-block weight on each machine. Three
examples illustrate why a Schnorr-only benchmark is insufficient.

| Machine | Published tapscript reference across three runs | Limiting operation |
| --- | ---: | --- |
| Apple M4 Pro | 1.56–1.59 s | RIPEMD-160 |
| Intel i5-12500 | 1.79–1.89 s | Schnorr verification |
| Intel i7-7700 | 3.48 s | Double SHA-256 |

These are single-thread Script workload references. Full node validation
also performs transaction parsing, UTXO lookup and commitment checks.
The comparison to make for each machine is the slowest arbitrary-program
workload on the new native implementation divided by the slowest deployed
tapscript workload on that same machine and build. A ratio above one
would identify a regression in the tested workloads. For scale, 1.56 s
over 4M WU is 390 ns/WU, while 3.48 s is 870 ns/WU. The RegScript pricing study compares repeated RegScript workloads with a same-host tapscript control.
[Published baseline and machine results](https://github.com/jmoik/varopsData/blob/4c9ea513d9d731926b174647f00f489db6017e23/README.md#machines) ·
[BIP 440 benchmark methodology](https://github.com/bitcoin/bips/blob/master/bip-0440.mediawiki#derivation-of-costs)

## Where the register bound comes from

For the current leaf let `a_i` be the absolute allowance. Execution
spends at most `4 × sum(a_i)` ticks. Since each allowance is bounded
by the effective weight of its own input, the same sum is at most
four times the effective weight of the block left after every other
byte is charged. [Per-input and block proofs](lean/RegScript/Compute.lean)

For the historical scalar leaf below, let `w_i` be the serialized physical witness of an executing register
input, including its framing, program, control block and annex.
Its outpoint, empty scriptSig length and sequence cost at least 41 base
bytes, or 164 WU. With depth-zero execution under BIP 360 PR 2388, the
smallest witness is `03 00 00 01 e9`. Its five bytes encode the item
count, empty stream, empty program and one-byte control block. Each such
input consumes at least 169 WU. For any subset of executing register
inputs in a block,

```text
B = sum(656 + 4w_i) = 4 × sum(164 + w_i) ≤ 16,000,000 work units.
```

Other block contents tighten this inequality. Counting annex bytes is safe
for this purpose because they consume real weight. Lean proves this ceiling
for any list of register inputs using their serialized witness sizes.
[Block funding theorem](lean/RegScript/NativeReceipt.lean)

A signature shared by delegation supplies authorization only. The budgets
stay with the physical inputs. The earlier compressed stack design also carries its own encoded
Script on every spend. The block-local prefix dictionary is outside these
drafts. [Register work counter](demo/register_vm.py) ·
[Stack work counter](studies/resource-accounting.md) ·
[Compression rules](studies/compressed-tapleaf.md#decompression-and-validation)

The register VM debits every dispatched instruction, including every iteration
of a nested repeat. A repeat's body is nonempty and repeat nesting is
limited to four. `HASH`, `CHAIN` and `PATH` reserve all hash rounds before
performing them. In the historical scalar leaf, `RIPEMD160`, `SHA1`,
`HASH256` and `HASH160` pay one unit per 64-byte compression block and
one setup unit per primitive hash invocation. The two-stage operations pay for both
invocations, including the second digest's padding block. RIPEMD-160
pays one more unit per four of its padded blocks, rounding up.

A register `MUL` costs two units including dispatch. Its two numeric
inputs are each at most nine bytes, and its two outputs encode the
halves of one 128-bit product. The aggregate work ceiling allows at
most 8,000,000 such products. Native timing
of decoding inputs and writing both destinations is still needed to
calibrate that charge.

For `r` rounds of scalar `CHAIN`, let `k = floor(prefix_bytes/64)`
and `b` be the padded block count of one complete preimage. Hashing
each message from scratch takes `r × b` logical blocks. The tariff
charges `k + r × (b − k)` for a nonempty chain and zero compression
blocks for zero rounds. The full blocks of the fixed prefix can be
processed once within this instruction. Each round resumes from that
state, incorporates the partial block and changing suffix, and finalizes
with the full message length. The round's compression charge includes the
fixed work of updating the counter, restoring the midstate and feeding
back the digest. Dispatch, vector traversal and chain setup are charged
once, even for a zero-round chain.

Across all explicit hash operations let `C` be the number of primitive
hash calls and `F` their charged compression blocks. A scalar chain
round counts as one call. Each call pays for at least one compression
block, so `C ≤ F ≤ B ≤ 16,000,000`. This bound covers a validator that
prepares each chain prefix once. Rehashing every prefix from scratch
would process up to 17 logical blocks per call under the 1,024-byte
preimage limit, giving the loose bound `17 × 16,000,000 = 272,000,000`
logical blocks. Under the historical 50-unit allowance and separate
per-round handling charge, the corresponding ceilings were below two million calls and at most 3,777,777 charged
blocks. Removing the charge increases the allowance most for short
serial hashes.
These bounds also cover work preceding rejection. TapSighash, annex,
TapLeaf, TapBranch and signature-challenge hashing lie outside these
explicit counters.
[Register dispatch and loops](demo/register_vm.py) ·
[Indexed hash charges](demo/indexed_hash.py) · [Policy hash charges](demo/register_policy.py)

Let `C_other` count primitive hash calls outside scalar `CHAIN`. Each
of those calls pays at least one additional unit for dispatch, setup or
segments. Let `V` count well-framed signature checks using registered
secp256k1 (ID 0), and let `Q` count `SIGHASH` requests.
Including dispatch, these cost 200 and 26 units respectively, so
`F + C_other + 200V + 26Q ≤ B`. This gives an upper bound of 80,000
registered secp256k1 checks. Each check reads its 32-byte message from a
source. Computing one transaction digest and checking `k` signatures
against it costs `26 + 200k` units for those instructions. This excludes
the curve load and operand preparation. The scalar leaf returned the
verdict. The current `BIP340SCHNORRVERIFY` requires it to match the
supplied expectation. Signatures of the wrong length fail before curve
verification. A well-framed invalid signature pays the full charge.
Explicit secp256k1 parameters pay the width-dependent tariff.
[Curve charges](register-curves.md#registry-and-work) · [Digest computation](demo/register_auth.py)

Failure also has a cost. The interpreter can inspect bounded operands
before discovering an invalid instruction or exhausted budget. For
example, a scalar path can stage up to 127 siblings of 32 bytes before
its hash debit. It still reads the witness forward and reserves the
whole hash cost before the first round. On a register spend,
exactly one witness argument must remain after removing any annex, program
and control block. The interpreter checks that count before the `SUCCESS`
scan. Reading past the end of the stream fails. Normal exit requires
exhausting the stream, while a structural `SUCCESS` skips execution.
[Scalar interpreter](demo/register_vm.py) · [Stream reader](demo/witness_stream.py)

The single witness item can exceed 520 bytes and is bounded by block
weight. A cursor can refer directly to the serialized payload. Across a
block, forward reads can consume each stream byte at most once, for less
than 4,000,000 witness bytes read by these instructions. The VM has 15
named registers and up to 1,000 combined result-stack and altstack entries.
At 520 bytes per stored value these hold at most 527,800 logical payload
bytes per running interpreter. With all 1,000 stack slots reserved, the
[archived flat verifier](https://github.com/JeremyRubin/regscript/blob/6a7337985f23d0e1b975a54a7aa93aa19fca4c2d/interpreter/README.md#memory-bound) uses 531,880 bytes on arm64. The optional hash-backed runner uses
37,656 bytes locally and authenticates larger values on each fetch.
Smaller reserves allocate stack cells on demand. Both profiles borrow
the witness bytes. Call frames, backend scratch, stored objects and the
host transaction occupy additional storage.

For the current `0xda` leaf, the arm64 workspace at full reserve uses
530,880 bytes in memory or 36,656 bytes with hash-backed registers.
Both keep the bank arena resident. An arena that exceeds the reserve
or uses `FILL` needs a separate allocation of up to 520,000 bytes. The
hash-backed reserve covers at most 32,000 bank bytes.
[In-memory workspace](interpreter/README.md#memory-bound) · [Hash-backed workspace](interpreter/hash-cells.md#workspace-size)

The current `0xda` leaf charges one dispatch for each truth test or
byte operation in the [portable loop study](studies/pricing/policy-loops.md).
Each reads at most two 520-byte spans.
[Transaction reads](register-script-introspection.md#indexed-transaction-fields)
also cost one tick each. At most 520 field bytes can reach the destination
per `TXGET`, or 8.32 billion bytes across a block before other charges.
To keep lookup time constant, the host should index parsed inputs and
outputs and cache the totals and authenticated paths. Rescanning the
transaction on each read could make validation quadratic. `LOADPATH`
still pays four extra ticks per 32-byte sibling.

In the archived scalar implementation at provisional version `0xe8`,
hash segment lists can consume at most 64 result-stack entries from
the top. Native policy instructions can access deeper values
as described below. Several bulk operations also have a cumulative
bound. `JOIN` and `SLICE` output, comparison width and loop-body byte
length each cost at least one unit per eight bytes. The same bound
applies to the combined operand lengths of `AND`, `OR`, `XOR`,
`INVERT` and `BYTEREV`. Across all these charges the total span is
at most `8 × 16,000,000 = 128,000,000` bytes per block.

Each byte operation debits one dispatch plus the total operand length
divided by eight and rounded up once, before it computes the result.
A 520-byte reversal costs 66 units. XOR of two 520-byte registers costs
131, including when both selectors name the same register. The result
has the length of the longest operand, so all results of these five
instructions together also occupy at most 128,000,000 bytes cumulatively
per block. These bounds count logical input and output bytes. Actual memory
traffic depends on how an implementation handles source and destination
aliasing, allocation and temporary storage.
[Register work accounting](register-script.md#work-accounting)

Vector traversal charges `ceil(q/8) + ceil(m/8)` per instruction for
`q` selectors and `m` expanded segments. The combined count of selectors
read and segment references traversed in successfully charged vectors
is therefore at most eight times their traversal debit. The interpreter
can charge the increase in `ceil(m/8)` before transferring each group.
Add the witness stream, program, annex, scratch storage and
allocator overhead when sizing workers. Queueing a separate materialized
VM or decompressed Script for every input would change peak memory
substantially. The compressed stack design had a separate tariff.
[Register Script rules](register-script.md#work-accounting) ·
[Compressed stack tariff](studies/resource-accounting.md#scope)

## Curve instructions

The VM starts each input with a reference to the prevalidated P-521
domain. A numbered load selects an immutable registry entry for one
dispatch. A successful explicit load validates a descriptor of at most 397 bytes,
including a generator membership check. Each executed load and signature
check pays its charge, including inside a `REPEAT`. Only the current
domain remains live. The structural success scan reads instruction
framing and looks up literal IDs without evaluating curve arithmetic.
[Instruction and tariff definitions](register-curves.md#registry-and-work)

### Bound for one signature check

A width-$w$ signature contains a response $s<n$. The challenge $e$
is computed with at most three tagged SHA-256 hashes over the nonce x,
key x and a 32-byte message, then reduced modulo $n$. Let $t$ be the
greater bit length of $s$ and $e$. The explicit verifier's joint scalar
loop has $t\le8w\le528$ iterations, with a four-entry point table and
at most one final modular inversion. Both scalars are at most 521 bits
on P-521. A false order changes the challenge reduction and response
bound without adding any loop driven by that order. A noninvertible
projective denominator gives a false result. [Group formulas](register-curves.md#explicit-point-arithmetic)

The x-only lift adds one bounded exponentiation on an odd modulus
congruent to 3 modulo 4. Its exponent is $(p+1)/4$. Binary powering
can evaluate it with fewer than $16w$ squarings and multiplications.
The verifier checks the candidate and returns false on failure or an
unsupported modulus. There is no factoring, primality test, or search
for a square root. The reference calculation of the right-hand side
and its final square check take three additional field products.

For the explicit point formulas, a full doubling uses ten products,
including squares. An ordinary addition uses 16. An equal-point
addition can use eight to detect equality and ten for doubling.
The first iteration starts at infinity. Including the three lift-check
products, up to 18 to set up the table and four to recover affine
coordinates, the generic algorithm can evaluate a check within
$25+28\max(t-1,0)+16w$ field products, or **15,837 at width 66**.
This counts binary powering. Backend exponentiation algorithms may
use a different schedule. The bound excludes conversion, inversion,
hashing, challenge reduction, additions and dispatch. Named backends
implement the prime-order group directly. [Native implementation](interpreter/native_curve.c)

### Block limits and pricing

The VM debits the signature charge after checking lengths and before
key lifting, challenge hashing or group arithmetic. It charges the same
amount on a well-framed invalid signature. The block budget divided by
the check price bounds the count before other debits.
[General work bound](#where-the-register-bound-comes-from)

| Selection | Work per check | Checks per block, upper bound |
| --- | ---: | ---: |
| secp256k1 ID 0 | 200 | 80,000 |
| P-521 ID 1 or initial register | 3,000 | 5,333 |
| Explicit, 1 B | 254 | 62,992 |
| Explicit, 4 B | 416 | 38,461 |
| Explicit, 8 B | 728 | 21,978 |
| Explicit, 32 B | 9,992 | 1,601 |
| Explicit, 48 B | 30,248 | 528 |
| Explicit, 66 B | 79,796 | 200 |

The named tariff requires a registered selection. A literal copy of a
registered descriptor pays the width-dependent explicit tariff. The
near-full-budget measurements include the stack-backed explicit backend.
[Native timings](studies/pricing/README.md#block-scale-measurements)

## Native policy control flow, witness reads and stack movement

The register interpreter takes operands from the authenticated program,
its registers, stacks and the same forward-only witness stream used by
the signature verifier. `ARG` reads a canonical CompactSize length and
up to 520 argument bytes, with a debit of `ceil(argument_bytes/8)`
in addition to dispatch. Each read advances the cursor.

The entry scan visits both arms of a conditional in wire order and
each encoded loop body once. A literal can be skipped by length. The
entry scan adds at most one linear pass over the decoded program bytes per
input, separate from the dispatch count. A streaming implementation
needs at most 32 conditional levels and four loop levels of nested
state. After the scan, only the selected arm executes and can consume
witness data. [Register Script scan](register-script.md#scan-for-success) ·
[Register interpreter](demo/register_vm.py)

For the resident C walker, let $P$ be the decoded program length and
$T$ the ticks debited during execution. **Control traversal takes
$O(P + T)$ time.** The directory scanner visits each stored routine
body once. An alias copies a descriptor. Scanning a call checks its ID
without entering the routine. During execution each instruction pays
a dispatch tick. A `BATCH` pays one dispatch for its header and one
for each call record up to the `ff` terminator. A branch skips the
unused arm by length. Closing a frame takes constant work, and a
`REPEAT` visits its body at most 256 times. The walker obtains a
signature position by subtracting the program origin from the header
address.
[Walker and routine directory](interpreter/verify.c) ·
[Position lookup](interpreter/values.c)

Program length alone gives a different comparison. A routine containing
$n$ ordinary instructions and $n$ calls to it can fit in $O(n)$ bytes.
Completing all calls requires $n^2$ body dispatches and at least $n^2$
ticks. With insufficient funding, execution stops at the failed debit.
For example, a single routine of $n$ empty constants written to register
zero, invoked by $n$ direct calls with a 100,000 CU allowance, gives
the following receipts in both the C and Python interpreters.

| $n$ | Decoded bytes | Dispatches | Ticks spent |
|---:|---:|---:|---:|
| 64 | 391 | 4,160 | 4,210 |
| 128 | 775 | 16,512 | 16,610 |
| 256 | 1,543 | 65,792 | 65,986 |

The traversal bound excludes host callbacks, initial memory clearing
and decoding. The [sighash assumptions](#commitment-checks-sighash-and-delegation)
below describe the host work needed on cache misses.

The RegScript leaf reads and replaces live entries by age using a
ring index. Removing either endpoint updates the first index or count.
These operations touch one value regardless of memory region depth. `FILL`
initialization makes its zero-backed slots live at entry for one declaration
tick. Obtaining fresh zeroed storage can still require clearing memory
in the host. Its size is bounded by the 520,000-byte arena per input.
[Register memory operations](register-script.md#memory-instructions-and-operands)

## Compressed stack Script and inherited costs

The codec computes the exact expansion length using checked arithmetic
over the encoding before emitting bytes. With encoded size `E`, expanded
size `L` and physical witness size `w`, `L <= E + w <= 2w`. At most `w`
opcode positions may be decoded, including positions in branches that
do not execute. A validator may scan once for `OP_SUCCESSx` and again to
execute. The position limit counts Script positions, so count both passes
when estimating CPU. A success opcode still requires a well-formed
encoding, a funded expansion, an authenticated leaf, and compliance with
the position limit through that opcode. [Compressed Tapleaf](studies/compressed-tapleaf.md#decompression-and-validation) ·
[BIP 342 validation order](https://bips.dev/342/#specification)

**The optional tariff tightens the inherited hash ceiling.**
Compression alone inherits BIP 342's signature budget.
An ordinary hash opcode can process a 520-byte argument, requiring up to
nine primitive compression blocks. A double hash takes at most one more.
Four million positions therefore give a conservative 40-million-block
ceiling for this class. This multiplication is loose because argument
preparation and other opcodes also consume positions. The same 40-million
calculation applies to deployed tapscript. With
the proposed shared tariff, each of these compression blocks consumes
at least one work unit, bringing their total below four million. The
Python stack model always charges these hashes, so its timing cannot
stand in for the compression-only deployment. [Standalone compression](studies/compressed-tapleaf.md#decompression-and-validation) ·
[Shared tariff](studies/resource-accounting.md#one-work-counter-per-input) ·
[BIP 342 resource limits](https://bips.dev/342/#resource-limits)

**Ordinary stack movement remains outside the hash tariff.** The 1,000-item
main-plus-altstack limit bounds live element payload at 520,000 bytes. It
does little to bound cumulative copying. With vector-backed stacks a deep
reorder can move up to 1,000 slots. Multiplying by the position ceiling
gives a deliberately loose four-billion-slot movement envelope. A slot
move can be a move of a small object or reference. This figure is neither
a byte count nor an attainable timing measurement. Existing tapscript
has this exposure as well. Retain constant-space conditional tracking
and benchmark stack movement and allocation against existing tapscript
before deciding whether these operations need a debit.
[BIP 342](https://bips.dev/342/#resource-limits) ·
[Bitcoin Core Script interpreter](https://github.com/bitcoin/bitcoin/blob/master/src/script/interpreter.cpp)

The stack tariff caps nonempty signature-opcode charges at 80,000 per
block or raw signature-hash pushes at 160,000 when considered separately.
The vector hash accepts at most 64 segments totalling 1,024 bytes and
costs at most 25 units. Unpack emits at most 256 items, costs at most 768
units, and must check the combined stack limit before emitting results.
The indexed operations reserve their full round cost and charge setup
even at zero rounds. These operations all draw on the same balance.
Distinct real costs per unit, especially Schnorr verification, prevent
converting the balance directly to seconds. [Shared tariff](studies/resource-accounting.md#one-work-counter-per-input)

**The plain compressed demo is a partial validator.** Its wrapper expands
before authenticating the root. The executor authenticates the root for
selected experimental profiles, while the plain compressed path relies
on its caller, including on `OP_SUCCESSx`. It checks the opcode limit
after the scan. Follow the draft order in an integrated implementation,
stop at the first over-limit position and use the physical witness length
without repeatedly serializing the witness. The Python expansion copies
its output buffer and the interpreter keeps a list of nested conditions.
Streaming or a single bounded allocation and Core's constant-space
condition tracking avoid those temporary costs. [Compressed entry point](demo/script_vm.py) ·
[Expansion model](demo/inline_repeat.py) · [Bitcoin Core conditional stack](https://github.com/bitcoin/bitcoin/blob/master/src/script/interpreter.cpp#L260)

## Commitment checks, sighash and delegation

An ordinary P2TR script path checks the internal key's elliptic-curve
tweak and parity after reconstructing the Merkle root. P2MR compares the
reconstructed root directly with the spent output. Delegation adds a
transaction-level scan to inputs using that feature. Its cost and the
commitment-authentication savings belong in an end-to-end comparison.
[BIP 341 script validation](https://bips.dev/341/#script-validation-rules) ·
[P2MR](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki)

Let `P` be the number of relevant P2MR inputs and `M` the total number
of physically supplied 32-byte Merkle siblings. Let `E_total` be the
total encoded leaf payload in those inputs. Then
`164P + 32M + E_total <= 4,000,000`. With a precomputed tag midstate,
each TapBranch takes two SHA-256 compression blocks and each TapLeaf
takes at most `E/64 + 2` for the version, size prefix, leaf and padding.
Thus `2M + 2P + E_total/64 <= 250,000` bounds authenticating the raw
paths once. A compressed presentation also authenticates the decoded TapLeaf.
Its hash input is bounded by the decoded-size limits above. Cache the selected leaf and use the same fold for exported
ancestors. [P2MR](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki) ·
[Delegation validation](scoped-authorization-delegation.md#transaction-level-validation)

**The sighash charge assumes shared transaction hashes.** Hash the
outpoints, amounts, spent scripts, sequences, and outputs once for all
inputs. Reuse the applicable single-output hash, leaf, and annex for
checks in the same input. Hashing the same transaction fields for each
request could make total work grow faster than the input count. Spent
scripts come from the UTXO set and can occupy more bytes than the block
that spends them. The model receives these hashes already computed.
Each `SIGHASH` pays 25 units plus one for the instruction, giving the
615,384-request cap.

The VM fills one cache slot on first use of a hash type at the current
position. Each `SIGHASH` requests at most one digest from the host.
For example, `DEFAULT`, `ALL`, `DEFAULT` at the unset position require two
requests. Changing to a header offset invalidates all seven slots,
and returning to the unset position makes the next `DEFAULT` miss again.
Each invocation pays the full charge even on a cache hit. Reading the offset takes constant time.
`BIP340SCHNORRVERIFY` consumes the supplied message directly. Stack Script can
likewise use many code separators. Reuse transaction aggregates across
sites and ensure P2MR selects the precomputation in the host validator.
[Register digest cache](demo/register_auth.py) · [Signature context](demo/script_vm.py) · [BIP 341 common signature message](https://bips.dev/341/#common-signature-message) ·
[Bitcoin Core transaction precomputation](https://github.com/bitcoin/bitcoin/blob/master/src/script/interpreter.cpp#L1322)

**Delegation needs one backward pass.** At each input, remove the
targets it exports before adding its own request. Any target left at
the end invalidates the transaction. When a delegation requests its
first export, the scan can skip removing that hash because it would
immediately add it back. Each input therefore makes at most one set
operation per path hash, or `P + M` operations in total. The maximum
ratio is 129 operations per 4,266 WU at depth 128, giving at most
120,956 set operations per block.

The fused scan stores only pending targets and constant working space
for the current proof. Even failing scans need at most 23,529 distinct
keys per block (752,928 bytes before table overhead). A validator that
separates proof checking from delegation resolution can cache all path
hashes in at most 3,870,592 bytes before metadata.
[Backward resolution](scoped-authorization-delegation.md#backward-authorization-resolution) ·
[Weight and memory bounds](scoped-authorization-delegation.md#witness-size-and-validation-cost)

The operation count alone does not bound the cost per lookup. An ordered
set gives a worst-case logarithmic bound per operation. A hash table
needs protection against pathological lookup behavior. Searching earlier
inputs afresh for every delegate, refolding paths, or executing a prior
signer on demand would lose the bound. The signer executes once and
every input must independently validate. Keep transaction-level decisions
bound to the ordered, witnessed transaction, applicable flags and spent
outputs. An input cache hit cannot discharge a transaction's delegation
requirements by itself. A signed two-input transaction exercises the
reference scan, witness framing and ordinary source validation. Full-node
integration and native worst-case timings remain open.
[Delegation vector](scoped-authorization-delegation.md#test-vectors) ·
[Executable replay](demo/test_delegation.py)

## What the signed applications actually cost

This benchmark used the signed vectors at revision `5f7edb40`, before
the change to the `REPEAT` operand. The applications link to replacement
vectors for the current encoding.

| Published depth-one spend | Physical witness | Work units | VM dispatches | Full padded SHA-256 blocks | Charged SHA-256 blocks | Python median ms/input | Weight-only maximum inputs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 27-chain one-time Winternitz | 582 B | 470 | 90 | 138 | 138 | 0.264 | 5,361 |
| Standard FIPS 205, original signature and annex | 14,914 B | 5,868 | 871 | 4,089 | 2,561 | 2.520 | 265 |
| Standard FIPS 205, annex-free signature | 8,222 B | 5,880 | 871 | 4,119 | 2,573 | 2.492 | 476 |
| Certified subtree directory, original signature and annex | 12,923 B | 5,375 | 756 | 3,989 | 2,471 | 2.284 | 305 |

Each row serializes the original signature and any signed annex with the
single-stream framing. The capacity column divides 4,000,000 by the sum of
164 WU and the witness size, rounding down before block and transaction
overhead. For standard
FIPS the change saves 31 WU per input, or 7.75 virtual bytes before
transaction-level rounding. For the 27-chain WOTS signature, the single CompactSize length occupies three
bytes where the two old lengths occupied two, adding one WU.

Timings are single-worker medians of nine batches of 25 validations on
CPython 3.14.2, Darwin arm64, using the current framing. Each run includes
Merkle authentication, any annex and VM execution, with transaction
aggregates prepared in advance. Earlier published timings used paged
witnesses and the earlier work tariff. These signed-input timings measure
fixed round counts and exclude transaction parsing, UTXO access, scheduling
and other consensus checks. Native worst-case block time and peak RSS remain
unmeasured. Reproduce the measurements with
`python3 demo/time_signed_validation.py`.
[Timing tool](demo/time_signed_validation.py)

* **27-chain WOTS.** The prescribed signer uses 129 verification rounds.
  The actual acceptance rule also permits a nonzero omitted suffix. A
  valid signature can use up to 204 rounds and 545 units, within the
  bare witness budget of 1,153. A witness that fails its final commitment
  check can present digits requiring up to 405 rounds, subject to the
  meter. Completing all 405 rounds and reaching that check would cost
  746 units, also within that budget.
  The 26-chain one-time draft checks its sum of 543 before running the
  chains. Every accepted spend performs 263 rounds and uses 592 of the
  2,976 available units.
  The 22-chain radix-64 study uses 245 rounds and 533 units. Its
  expensive randomizer search is borne by the signer.
  [Compact profile study](compact-wots-study.md) · [One-time draft](one-time-wots.md)
* **Standard FIPS.** Let `R` be total WOTS+ rounds and `A` the number of
  nonempty chains. Each active chain shares one full prefix block. The
  total credit over all chains is `R − A`. The 199-byte program costs
  `3,886 + R + A` work units and `579 + R + A` charged compression
  blocks. The corresponding full padded preimages contain `579 + 2R`
  blocks. With `R ≤ 3,570` and `A ≤ 245`, at most 7,701 units and
  4,394 charged blocks suffice. The 8,222-byte depth-one witness
  supplies 33,544 units, leaving at least 25,843 units for every signature.
  An input that executes this template weighs at least
  `164 + 8,222 = 8,386` WU. At most 476 such inputs fit by weight.
  Their successful executions can therefore account for at most
  **2,091,544 charged blocks per block** (`476 × 4,394`).
  Transaction and block framing further limit the available weight.
  [Exact program and round bound](slh-dsa-sha2-128s-script.md)
* **Directory, hybrid policy and signing.** A directory spend verifies
  the single opening carried in that witness. A validator never fetches
  the 360 KiB enrollment archive or verifies all 512 subtrees. The hybrid
  policy executes only the selected WOTS or recovery branch. The 27-chain
  signer's expected 7.49 billion randomizer trials are a wallet-service
  DoS and key-retirement consideration. Authorize signing requests
  before starting that search, and preserve one-time key retirement
  across cancellation, retries and crashes. Block verification incurs
  none of that search. [Directory spend](compact-slh-signatures.md) ·
  [Hybrid policy](p2mr-hybrid-signatures.md) · [Key retirement](one-time-wots.md#key-retirement)

### Native cost of the scalar chain loop

The original funded FIPS fixture contains 245 WOTS+ chains, 227 of them
nonempty, and 1,755 rounds. Each round's 102-byte message is the
82-byte fixed prefix, a four-byte big-endian counter and the 16-byte
state. After the first 64-byte prefix block, exactly one padded block
remains per round. A single-thread microbenchmark on an Apple M4
MacBook Air (Darwin 24.6.0, arm64, Apple clang 16.0.0 `-O3`, OpenSSL
3.6.2) timed the following three kernels. Each made the same 1,755
`SHA256_Transform` calls, one chain at a time.

| Timed kernel | Median µs for all chains | Range across 25 trials |
| --- | ---: | ---: |
| Live chain with counter, midstate restore and truncated-digest feedback | 89.28 | 87.39–92.96 |
| Replay of the same padded blocks with a dependency on the previous output | 85.45 | 84.93–90.12 |
| Serial transforms on a fixed block, carrying the SHA-256 chaining value forward | 73.13 | 72.74–77.20 |

To reproduce the workload, trace the `funded` signature and its
TapSighash using the reference verifier. In layer and chain order, record
the 82-byte prefix, one-byte starting digit, 16-byte initial state and
16-byte expected endpoint. The SHA256 of the concatenated 245 records
is `2ae8aae6e5bd266bf2097dc67b8c819d42424afbac210bbcb8ad8499e107e309`.
Before timing, compute the prefix midstate and initial padded tail for
each chain and obtain every replay block and expected digest by hashing
the complete 102-byte messages. [Signed fixture](demo/vectors/fips205_scalar_199_spend.json) · [Reference trace](demo/fips205_reference.py)

The live loop restores the eight midstate words, sets the counter's
low byte, transforms the tail and writes the first four digest words
in big-endian order to the tail's state field. Replay restores the same
midstate and reads the next precomputed block. Its byte address depends
on the low bit of the previous transform's first word XOR its expected
value, which gives a zero offset on the fixture. Both kernels must
return all 245 expected endpoints. The fixed-block control initializes
the midstate only at chain entry and computes different digests. Use
non-inlined kernels, consume every endpoint in a volatile batch
checksum, warm each kernel for 30 passes, then rotate through all six
orders over 25 trials. Each timing is the monotonic elapsed time for 160
passes divided by 160.

The live loop took a median **3.6% longer** than the dependent replay
and **21.7% longer** than the fixed-block control, using paired trials.
Replay includes dependent address calculation and table reads. The
fixed-block control carries state between transforms differently. These
comparisons support including fixed per-round handling in the transform
price for this implementation. The measurements exclude prefix setup,
VM dispatch and transaction validation. Calibration across CPUs and
native mixed-workload blocks remains open.

## Network exposure and activation decision

A late-invalid candidate can incur nearly all funded work up to rejection.
Invalid relay submissions pay no on-chain fee. Replacements, competing
blocks, reorgs and cache eviction can repeat validation. The per-block
limit gives no ceiling on CPU per peer per minute. Check block weight
and transaction structure before queuing new execution. Bound in-flight
work and memory, deduplicate identical witnessed requests with the
relevant context, and preserve independent handling of an alternative
witness for the same txid. Reserve per-worker scratch when execution
starts and release it at completion.

Measure peak memory during initial witness decoding too. An executing
register input has three witness items, or four with an annex, regardless
of stream length. Across a mixed block each item occupies at least one
physical length byte, giving a loose ceiling of
four million item descriptors per block. A representation with 24-byte
descriptors could spend roughly 96 MB on descriptors alone at that
ceiling, before allocator capacity and payload storage. This is an
inherited serialization cost. Core's packed witness supports forward
iteration, while indexing in a loop repeatedly scans prior entries.
Its deserializer also uses an intermediate vector of vectors, so its
retained packed size and its peak decoding memory are different metrics.
[Witness framing](https://bips.dev/141/#transaction-id) ·
[Bitcoin Core witness representation](https://github.com/bitcoin/bitcoin/blob/master/src/script/script.h#L646)

The following work remains before selecting activation parameters.

1. Compare an independent implementation with the register draft and
   its vectors, including branch boundaries, loops, SIGHASH offsets,
   termination and work charges.
2. Exercise the complete validation entry point with commitment failure,
   late rejection, and mixed P2MR and ordinary inputs. Verify commitment
   authentication order and transaction-hash reuse. When delegation
   activates, verify a single delegation scan across parallel input checks.
3. Measure block validation time, peak RSS and relay queue behavior in
   the intended native implementation. Use existing tapscript on the
   same hardware as the baseline. Compare Schnorr, ordinary hashing and
   deep stack movement on tapscript with their register counterparts.
   Include register dispatch, branch selection, segment handling,
   indexed hash rounds, and SIGHASH cache misses across positions.
   Compare blocks dominated by 520-byte `REDUCE` with blocks mixing
   reductions, hashes and signature checks at the same effective weight.
   Test x86-64 and ARM with compiler vectorization enabled and disabled.
   Measure witness decoding and
   cold spent-output access for both script systems. Publish results
   for slower supported hardware and multiple worker counts before
   selecting the tariff.
