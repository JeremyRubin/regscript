# Scalar chains, vector maps and sequential read pricing

In the first RegScript verifier, replacing a 35-chain batch instruction
with a counted loop added just 16 program bytes. It also raised the
number of executed instructions from 151 to 1,131. The current scalar
program takes 157 bytes. Its 8,052-byte depth-one witness funds
every valid signature without an annex. Direct [`CHAIN` inputs](../register-script-introspection.md#chain-inputs)
let the verifier read each 16-byte state and indexed digit in a single
dispatch. The complete verifier executes 392 instructions. Each version checks
a standard SLH-DSA-SHA2-128s signature on its P2MR transaction digest.

An earlier flat verifier reused the full prefix blocks within each
nonempty chain. Its 199-byte program fit every valid signature into an
8,222-byte witness without an annex. The verifier charged
`3,886 + R + A ≤ 7,701` units, with `R` rounds and `A` nonempty chains.
A trial that also charged separately for each round used
`4,285 + 2R + A ≤ 11,670` units and needed an 11,620-byte witness for
the upper bound.

Today’s program returns to charging the full padded input on each round.
[Historical work bounds](../validation-dos-audit.md#where-the-register-bound-comes-from) ·
[Current work rules](../register-script.md#work-accounting) ·
[Current signed example](../slh-dsa-sha2-128s-script.md#test-vector-and-reference-implementation)

The first three historical programs differ in the code
that produces the 35 WOTS+ endpoints in each of seven layers. All use
the same historical framing and charge one unit per 240-byte page.

| Register chain computation | Program B | Instructions executed | Witness B before annex | Witness B funding all valid round counts |
| --- | ---: | ---: | ---: | ---: |
| Dedicated `CHAINS` | 199 | 151 | 8,253 | 13,061 |
| `MAP(CHAIN)` | 200 | 151 | 8,254 | 13,061 |
| Counted `REPEAT 35` with scalar `CHAIN` | 215 | 1,131 | 8,269 | 16,374 |

The first two rows have verified, unpadded signed vectors. The scalar
row's 8,269 bytes are its serialization before funding. Its signed
vector uses the fully funded witness. All three retain the indexed
Merkle path operation. [Batch and map replays](../demo/register_stream.py) · [Scalar replay](../demo/reg_scalar_trial.py)

## What the loop computes

For each lane `i`, start from signature value `S[i]` and the verified
digit `d[i]`. For `j = d[i] .. 14`, replace the state by the first
16 bytes of `SHA256(P || BE4(i) || BE4(j) || state)`. Return the
35 final states in order. A digit of 15 returns the starting state.
The caller supplies the prefix, dimensions, end, counter width and
truncation. The signed-vector tests compare each of the 245 endpoints
against an independent call to the scalar operation. [Equivalence tests](../demo/test_vector_hash.py)

The scalar register loop executes `SLICE`, `READ`, `CHAIN` and `COLLECT`
for each of the 35 lanes. The map selects the same digits, reads the same
35 witness elements and produces the same ordered endpoints inside one
instruction. The meter charges the following fixed work per WOTS+ layer.

| Fixed charge in work units per layer | `REPEAT 35` | `MAP(CHAIN)` |
| --- | ---: | ---: |
| Dispatch loop or map, plus four instructions per scalar lane | 141 | 1 |
| Read the scalar loop's 19-byte body, rounded up to 8-byte groups | 3 | 0 |
| Extract one digit per explicit `SLICE` | 35 | 0 |
| Resolve scalar prefix operands (four units per lane) | 140 | 0 |
| Set up the hash chains | 70 | 10 |
| Accumulate endpoints with explicit `COLLECT` | 95 | 0 |
| **Fixed subtotal** | **484** | **11** |

For scalar `CHAIN`, the historical meter charges once for the group of three source
selectors and once for each source (prefix, three zero bytes, lane index).
Chain setup adds two units per lane. The map receives the prefix once and
charges ten setup units for one prefix, 35 states and 35 starts. Scalar
`COLLECT` rebuilds the growing tuple of endpoint references and scans
its lengths on each append, paying `ceil(k / 8)` for endpoint `k = 1..35`.
The map appends to a list and returns the vector once. Reading the witness
pages costs the same in both programs.
[Register instructions](../demo/register_vm.py) · [Hash tariffs](../demo/indexed_hash.py) · [Map implementation](../demo/vector_hash.py)

Both forms pay three units per actual WOTS+ round. Replaying the same
digits and chain inputs from the funded map signature's first layer gives
255 rounds and the same 35 endpoints, costing 1,249 units for the loop and
776 for the map. Across all seven layers the fixed difference is
`7 × (484 − 11) = 3,311` units. The larger enclosing loop body (81 bytes
versus 66) costs two more units once. That accounts for the complete
verifier's fixed cost of 5,714 versus 2,401.
[Signed map vector](../demo/vectors/studies/register_map_spends.json) · [Scalar and map programs](../demo/register_fips205.py)

The register interpreter reuses the loop body on each iteration. The
dispatch count describes this interpreter, and the fixed charge describes
its tariff. Neither measures native validation time. An alternative rule
could define the map by the corresponding scalar loop, including input
reads, lane indices, ordered outputs and resource charges. A validator
could then batch independent lanes under either encoding. For each WOTS+
layer, both encodings perform exactly `sum(15 - d[i])` logical hash rounds
over the 35 digits. The digits determine the work within that static bound.

### A result vector for a counted register loop

The scalar leaf can implement its current `COLLECT` in linear total time.
Its instructions cannot retain an alias to a vector in another register.
The destination can therefore own a list of immutable byte strings and a
running byte count. Appending preserves the existing ordinal and size
checks, and the body can still read the partial vector. This implementation
choice leaves the existing program and its specified charges intact.

A separate experiment gave `REPEAT` an optional result. In pseudocode,
the WOTS+ portion of one layer becomes

```text
REPEAT 35 INTO roots
    digit = digits[i]
    state = READ(16)
    roots = CHAIN(prefix || BE4(i), state, digit, 15)
END
```

At each iteration's end the loop appends the current byte string in
`roots` to a private list. On loop exit it writes the completed vector
to `roots`. Ordinary register writes and witness reads still occur in
order. Each nested collecting loop owns its list. The trial allowed at
most 64 elements of up to 520 bytes each and 2,048 bytes in total per
list. The 35 endpoints occupy 560 bytes, so the next hash consumes 35
ordered segments. The same loop can collect the 14 FORS roots directly.

| Full register verifier | Program bytes | Dispatched instructions | Fixed work units |
| --- | ---: | ---: | ---: |
| Existing scalar loop with `COLLECT` | 215 | 1,131 | 5,714 |
| Collecting loop for WOTS+ | 213 | 886 | 5,048 |
| Collecting loops for WOTS+ and FORS | 209 | 872 | 4,799 |
| Existing `MAP(CHAIN)` for WOTS+ | 200 | 151 | 2,401 |

The temporary interpreter used a three-byte collecting-loop header with
the result register in the destination nibble. It charged one unit per
append and retained the scalar instruction and hash charges. Each row adds
three units per WOTS+ hash round. Both collecting variants verified fresh
OpenSSL SLH-DSA-SHA2-128s signatures over their own transaction digests
with a funding annex. The loop remains sequential. A map additionally
specifies how to obtain each lane's input and that the lanes are independent.

### Scalar register loops writing to the main stack

A **199-byte** program runs the complete verifier using ordinary `REPEAT`
and `SLICE`, including the 32-byte commitment to the key and context
fields. Each of seven WOTS+ loops reads 35
signature elements in order. Each scalar `CHAIN` pushes its endpoint.
The next hash takes its prefix from registers and the last 35 stack items
in insertion order. FORS uses the same layout for its 14 roots. No loop
builds a vector register or drains an altstack.
[Compiler](../demo/register_fips205.py) · [Signed comparison](../demo/register_stream.py)

| Page-priced register verifier | Program bytes | Dispatches | Fixed work units | Witness bytes before annex | Witness bytes funding every round count |
| --- | ---: | ---: | ---: | ---: | ---: |
| Dedicated `CHAINS` | 199 | 151 | 2,401 | 8,253 | 13,061 |
| `MAP(CHAIN)` | 200 | 151 | 2,401 | 8,254 | 13,061 |
| Scalar `REPEAT`, explicit `SLICE` | 199 | 871 | 4,285 | 8,253 | 14,945 |
| Optional indexed byte operand | 194 | 626 | 4,039 | 8,248 | 14,699 |

The 215-byte scalar program above provides the starting point. Direct
stack results remove the two-byte WOTS+ `COLLECT` and the four-byte
FORS `JOIN`. Reading the original 128 metadata bytes as two 64-byte
fields removes seven program bytes while authenticating exactly the same
preimage. Encoding the counter width (1–8) and output size (1–32) in a
single byte saves three more bytes across two `PATH` instructions and
one `CHAIN`. Those common encoding improvements could also benefit the
earlier batched program.

In experimental leaf `0xe8`, register destinations 0–14 name byte strings.
Destination 15 pushes a scalar instruction result onto the main stack.
A segment-list selector `0x80 + (n - 1)` takes the last 1–64 stack items,
oldest first, leaving earlier items in place. Each read must have enough
items. The stack holds at most 1,000 items and must be empty at exit.
The program retains the scalar address-dependent hash
chain, the serial Merkle-path fold, digit extraction and checksum. This
leaf disables `MAP`, `CHAINS` and `COLLECT`.
[Interpreter](../demo/register_vm.py) · [Spend and rejection tests](../demo/test_register_stack.py)

The entire WOTS+ loop occupies 18 program bytes. Its three
instructions execute once per lane. The enclosing layer has already
assembled the shared prefix and verified the 35 digits.

```text
50 23 0f                  REPEAT 35, body length 15
30 cc 00 01 01              SLICE r0, one byte of r12 at loop index i
06 10                       READ r6, 16 bytes
ef 06 00 0f 6f 02 0b 30     CHAIN -> stack, state r6, start r0, end 15,
                              counter width 4, output size 16, prefix (r11, i)
```

Each form pays three further work units per WOTS+ hash round. The
199-byte scalar program costs 1,884 more fixed work units than dedicated
`CHAINS`. Both scalar programs were signed and verified with funding
annexes. The before-annex column describes serialization size.

**Optional indexed reads.** The prototype tested the function of
`OP_READNTHBYTEREG` as a source operand on `CHAIN`. It reads one byte
from the digit register at the current iteration and eliminates the
five-byte `SLICE`, giving a 194-byte verifier. A separate opcode would
have its own encoding cost. A hypothetical `OP_READNTHNIBBLEREG` could
instead read a four-bit digit directly from packed data. Its effect on
the complete verifier, including checksum handling, has not been
measured. The explicit `SLICE` meets the size target without either
extension. [Recorded indexed-byte spend](../demo/vectors/studies/register_stack_spend.json)

### Stack implementation

In the stack VM, compressed `REPEAT` denotes repeated bytes. A validator
can preflight the expanded length and stream those bytes into the Script
parser. A repeat body may even supply bytes inside a data push.
Each scalar invocation needs the right state, start, shared prefix and
encoded lane address on the stack. The repeat compresses those setup
instructions on wire. Their expanded lengths and decoded positions
still count against the physical witness budget with a streaming parser.
[Compressed Tapleaf validation](compressed-tapleaf.md#decompression-and-validation)

| Stack implementation, same comparison key | Encoded B | Expanded B | Decoded positions | Witness B funding every valid round count |
| --- | ---: | ---: | ---: | ---: |
| Dedicated `CHAINS` | 624 | 5,016 | 4,381 | 12,788 |
| Compressed loop of scalar calls | 665 | 14,809 | 12,459 | 17,016 |
| Scalar calls with 35 literal lane addresses | 1,384 | 11,785 | 10,009 | 13,201 |
| Scalar loop with a checked 14-byte address hint per layer | 680 | 13,423 | 11,066 | 13,222 |
| `VECTORIZE SHA256V_CHAIN` | 625 | 5,023 | 4,381 | 12,788 |

All rows execute separately signed spends. The first scalar loop emits
the lane address as three zero bytes and a separate low byte. Its nine
logical preimage segments incur an extra unit per hash under the model.
The next two encodings restore three units per round by reducing the
segment count. In the hint variant Script checks both its length and
its hash against the required address fields. Some keys require an
extra compression escape in the public-key commitment. [Scalar layouts](../demo/scalar_lane_layouts.py) · [Matched signed comparison](../demo/compare_vectorization.py)

## Scope of the vector operation

The program commits to a one-byte kernel selector. Two bounded operations
are defined. Both broadcast a shared prefix, append a fixed-width
big-endian lane ordinal and return one output per lane, in order.

* `MAP(CHAIN)` pairs each starting state with its own starting step.
  Each lane executes the scalar counter-addressed chain to a common end.
* `MAP(HASH)` hashes each input independently as
  `SHA256(P || BE(i,width) || input[i])[:size]`. Inputs may have different
  lengths. In the register leaf they come from a vector-valued register.

There are at most 64 lanes. Each kernel validates every lane and reserves
the aggregate work before hashing. The meter charges one grouped setup
and every logical SHA256 call. Implementations may process lanes serially.
The kernel table defines input arity, shared operands, output shape and
tariff. Extending it to arbitrary Script bodies would require additional
rules for stack effects, control flow, witness consumption and metering.
[Shared kernels](../demo/vector_hash.py) · [Register VM](../demo/register_vm.py)

## Where witness framing and read cost go

SegWit serializes an item count and a CompactSize length for each item.
For the historical register program, the stream is 128 metadata bytes followed
by 491 signature values of exactly 16 bytes. The program supplies these
widths. SegWit needs to frame only the 34 canonical pages, the leaf and
the control block. The data-item length prefixes fall from 492 bytes
to 34, and the outer item count falls from three bytes to one. This
accounts for the entire 460-byte saving. A variable-length field inside
a page stream would need an unambiguous length or another way to derive
its boundary.
[BIP 144 serialization](https://bips.dev/144/#serialization)

The earlier per-read tariff charged 987 units on this input. The per-page
experiment charges 34. The cursor moves only forward, every successful
read returns at least one byte and the program must consume the stream.
For a payload of `B` bytes over `p` nonempty pages, successful reads
collectively return at most `B` bytes and visit at most
`number_of_reads + p - 1` fragments. Hashing and dispatch still have
separate charges. Benchmarking short reads and page crossings in a
native validator is necessary to convert these bounds into a tariff.

Under page pricing the 199-byte program costs `2401 + 3 * rounds`.
Its unpadded witness funds up to 1,965 attainable rounds. The first
signature in the fixed vector fit. A separate run on one key and message
accepted 114 of 128 freshly generated signatures without an annex.
The standard checksum permits up to 3,570 rounds, so 13,061 witness
bytes fund the upper bound. With the same page pricing, the existing
streamed stack program takes 637 bytes for the comparison key, has an
8,865-byte unpadded serialization and funds the upper bound at 12,822
bytes. [Register pricing study](../demo/register_stream.py)

Run from the repository root. The signing options use OpenSSL for
fresh comparisons.

```sh
python3 demo/register_stream.py --per-page
python3 demo/register_stream.py --map
python3 demo/reg_scalar_trial.py
python3 demo/register_stream.py --stack
python3 demo/register_stream.py --sign-stack
python3 demo/compare_vectorization.py
python3 demo/compare_vectorization.py --sign
```
