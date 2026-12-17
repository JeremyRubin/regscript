# SQIsign Level I verification work

The complete SQIsign replay takes **4.07 billion RegScript ticks** under
a benchmark-only allowance, about **255 times** the current block budget.
It translates the reference RISC-V verifier. The direct RegScript
experiments below cut the cost of its first challenge calculation by
precomputing points for each public key. The two-dimensional response
chain and terminal split still account for most base-field products in
the reference verification. Signing for a 256-leaf subtree saves **3.59%**
on a matched full replay. [Full replay](#complete-signed-spend) ·
[Ancestor experiment](#one-leaf-per-challenge-prefix) · [Arithmetic profile](native_profile.md)

## Stock VM optimizations for the challenge kernel

The verifier needs the point `P + [k]Q`, where the signature supplies a
128-bit challenge `k`. The public key and its hint determine the basis
`P, Q`. A leaf for a known public key can commit to precomputed points.
Across the same signed challenge, that takes the work down from
**2,714,883 to 52,758 ticks**. The fastest harness uses **7,822 witness
bytes** and includes the table openings, slopes and result check.

| Stock RegScript implementation | Ticks | Tagged program B | Framed witness B | Median VM time |
|---|---:|---:|---:|---:|
| Six-limb ladder | 2,714,883 | 865 | 1,786 | 23.3 ms |
| Same ladder with faster field routines | 2,281,186 | 937 | 1,858 | 21.0 ms |
| Fixed key, 4-tooth comb with inline points | 1,081,143 | 4,580 | 4,731 | 9.9 ms |
| Fixed key, 5-tooth comb with inline points | 880,812 | 7,303 | 7,454 | 8.2 ms |
| Fixed key, 6-tooth comb with individual point hashes | 745,722 | 4,122 | 7,883 | 7.0 ms |
| Fixed key, 12-tooth comb with a Merkle root | 376,528 | 1,833 | 8,014 | 4.0 ms |
| Fixed key, 16-tooth comb with a Merkle root | 276,050 | 1,833 | 7,394 | 2.9 ms |
| Fixed key, eight position tables and checked affine slopes | **52,758** | **1,619** | **7,822** | **0.9 ms** |

All fixed-key rows use the faster six-limb field routines. The median
covers 21 signed calls on an arm64 Mac, including the stock C verifier's
authentication and SHA-256 host callbacks. Offline table construction,
4HALF decoding and transaction assembly happen outside the timer. A cold
run of the eight-table demo, including setup, assembly and all its checks,
took about 12.5 seconds. Its program reserves 30,000 CU (120,000 ticks).
Each row is a kernel harness. A complete SQIsign
leaf must also decode the signature, evaluate the isogeny chains and
check the final challenge hash. [Complete signed replay](#complete-signed-spend)

The generic speedup comes from accumulating multiplication rows in
registers and stopping borrow propagation once a limb absorbs the
borrow. It works with a basis supplied at execution time. The fixed-key
programs bind the basis and table commitments when the leaf is built.
Both accept every 128-bit challenge for that basis. [Field routines](field_fast.md)

In the **16-tooth comb**, each digit gathers 16 challenge bits spaced
eight positions apart. One doubling and one mixed addition per
digit suffice, for eight rounds. Each of the 65,536 table entries includes
an offset of `−P`. Starting at `P` keeps the running point in the form
`P + [m]Q` after every round, including zero digits. The basis builder
checks that the two points are independent at order two. This rules out
exceptional additions for those offsets. Building the table and tree took
about 1.45 seconds for this key. The leaf commits to the 32-byte root.
For each digit it reads a 164-byte point and checks 16 SHA-256 siblings
with `PATH`. [Table builder](comb_basis.py) · [RegScript comb](fixed_ladder.py) ·
[Jacobian doubling and mixed-addition formulas](https://www.hyperelliptic.org/EFD/g1p/auto-shortw-jacobian.html)

The **position tables** absorb the bit shifts into the points themselves,
so verification needs just eight affine additions and no doublings.
For each addition the witness supplies a slope. The program checks
`λ · (x₂ − x₁) = y₂ − y₁` and verifies the denominator is nonzero,
then computes both coordinates of the sum. Independent signed-fixture
replays reject changed points, slopes, paths and outputs. Both fixed-key
methods compute the same affine x-coordinate as the reference. The
complete NIST C verifier accepts the signature with that kernel supplied
as `(x, 1)` at its challenge isogeny. [Window layout and checks](window_ladder.md) ·
[Reference handoff check](kernel_handoff.py)

```sh
python3 demo/sqisign/native_ladder.py --fast --runs 21
python3 demo/sqisign/fixed_ladder.py --fast --table merkle --teeth 16 --runs 21 --export build/sqisign/ladder/comb-16.reg
python3 demo/sqisign/window_ladder.py --bits 16 --runs 21 --export build/sqisign/ladder/window-16.reg
```

## Native RegScript and the instruction set

A three-point ladder computes a point from the verifier’s challenge.
For the signed example, the direct RegScript ladder takes
**2,714,883 ticks**. The translated RISC-V program takes **87,303,449
ticks** for the corresponding 128 iterations. Both start with the same
challenge and projective points. The direct program matches both
reference output coordinates byte for byte.
[Signed fixture and comparison boundaries](native_profile.md)

| Challenge ladder | Work in ticks | Raw program B | Tagged 4HALF program B |
|---|---:|---:|---:|
| RV64 region, first 128 iterations | 87,303,449 | Part of full leaf | Part of full leaf |
| Native, 11 × 30-bit limbs | 10,638,504 | 1,356 | 665 |
| Native, 6 × 55-bit limbs | 2,714,883 | 2,391 | 865 |

The native rows include input reads, structural scan and checking the
expected output. The RV region starts at the first loop body. Its complete
ladder costs 262,033,460 ticks over 384 iterations because the generic
reference function scans six 64-bit words. For a 16-byte challenge the
last 256 bits are zero. Each zero bit updates the other two points and
leaves the returned point untouched. Comparing the first 128 iterations
isolates the benefit of native execution from that change in loop bounds.

The demo uses Clang to read the C function `ec_xDBLADD`. It extracts the
19 field operations the reference uses to double one point and add two
points with a known difference. The ladder driver stores the points in a
RegScript array and repeats one `BATCH` for each bit of the challenge.
Two cursors read values from a circular bank. Each routine writes its
result back to that bank. The harness starts from the decoded points and
challenge. It measures the ladder with those inputs.
[Clang front end](field_formula.py) · [Ladder driver](native_ladder.py) ·
[Extracted formula](ladder_formula.json)

Run from the repository root with Python 3, Node.js, Make, and C and C++
compilers. The command exports the annotated assembly and runs both layouts
through P2MR authentication and the stock C interpreter. It also checks
the zero challenge, an altered challenge, and invalid difference points.
The signed six-limb run took about 25 ms on an arm64 Mac. That timing
covers the interpreter call, including its leaf authentication callback.

```sh
python3 demo/sqisign/native_ladder.py --export build/sqisign/ladder
```

Open `build/sqisign/ladder/ladder-6.reg` to see the `INVOKE` instructions
grouped under the C field calls that generated them. Supply
`--source build/the-sqisign` to regenerate the formula from the pinned
NIST v3 source. The default replay uses the checked-in formula and
coordinates. [Capture the coordinates from the signed spend](native_profile.md#reproduce)

### Where faster arithmetic would help

The response’s two-dimensional isogeny chain accounts for 110,024 of the
signed verifier’s 165,716 base-field multiplications. A hand-written native
implementation of its theta point map lets us change the schedule and
field arithmetic independently. On the dual-domain test point, changing
from explicit `CALL`s to a cursor `BATCH` saves 356 tagged bytes and 93
ticks with six limbs. Changing the batched field routines from eleven limbs
to six saves **49,397 ticks per map** at a cost of 189 tagged bytes. The
result matches all four reference coordinates. [Theta point replays](theta.md) ·
[Signed verifier profile](native_profile.md)

On the signed spend the reference evaluates 16 ordinary point maps and
1,554 dual-domain maps. Their inputs depend on the signature, so the
public-key table used by the challenge kernel does not supply these
points. For the dual-domain example the faster row multiplier and
shorter borrow propagation bring the original 17,359 ticks down to
14,550. Fusing the Hadamard transform and deferring carries brings it
to **13,256 ticks**, at 1,035 tagged program bytes. The eight scalar
output coordinates still agree with the reference.
[Fast canonical replays](theta.md) · [Fused theta study](theta_lazy.md)

Counting only fixed inner operations of the 1,570 point maps gives a
floor of 17,763,064 ticks for the original six-limb implementation,
16,382,744 for the faster canonical routines, and 16,489,240 for
the fused schedule. The bounds count different subsets
of instructions. All three exceed the 16-million-tick block budget before
the other verifier work. A new arithmetic algorithm or point map needs
its own measurement. [Canonical bounds](native_profile.md#work-floor-for-the-six-limb-theta-point-maps) ·
[Fused bound](theta_lazy.md#work-floor-on-the-signed-verification-schedule)

These measurements make wide modular arithmetic the first ISA experiment
to pursue. The prototype keeps the six-limb dual-domain point map and
executes selected scalar operations in C at the Level I prime. Each
call reads two 48-byte operands and writes one 48-byte result. The model
charges one tick per four bytes moved and leaves the arithmetic tariffs
open. Let M, A and S be the added prices per multiplication, addition and
subtraction. [Instruction experiment and cost model](theta_isa.md)

| Six-limb dual-domain point map | Tagged 4HALF B | VM ticks | Modeled I/O ticks | Added arithmetic tariff |
|---|---:|---:|---:|---|
| Stock | 682 | 17,359 | 0 | Included in VM |
| Wide multiply | 419 | 8,279 | 720 | 20 M |
| Wide multiply, add and subtract | 223 | 2,264 | 3,024 | 20 M + 32 A + 32 S |

The multiply-only candidate beats the original stock schedule on this
point if its arithmetic costs **under 418 ticks per multiplication**.
Against the 13,256-tick fused stock program, this same candidate needs
to cost **under 212.85 ticks per multiplication**. Fitting
the complete verifier is a stricter test. Reloading two operands and
storing one result for each of the 568,086 base-field operations in the
signed reference profile would cost **20,451,096 ticks** for transfers
alone at that illustrative price, assuming a square uses the multiply
interface. A useful next experiment is to let a field operation consume
bank entries directly or reuse a register result in the next operation,
then count the bytes actually moved. The candidate prices and the full
native signature-verification cost are still open.

## Complete signed spend

The full benchmark translates the NIST v3 `p324_3` RISC-V verifier to
RegScript word and byte instructions. One array holds the RISC-V
registers and another holds 448 KiB of its memory. A routine uses a
balanced tree of `IF` statements to choose the next block of code to run.
The loop stops when the translated verifier returns.

The program embeds the public test key from known-answer test zero. It
reads the 200-byte signature from the witness and obtains the transaction
digest with `SIGHASH_DEFAULT`. The spend passes only if the signature
check passes and the witness stream ends there.

| Quantity | Signed fixture |
|---|---:|
| Decoded program | 315,492 B |
| Tagged 4HALF program item | 47,990 B |
| Signature argument | 200 B |
| Serialized depth-one witness | 48,229 B |
| Executed RegScript instructions | 2,200,453,208 |
| VM work | 4,072,609,971 ticks |
| VM elapsed time, three runs on an arm64 Mac | 33.84 s, 35.20 s, 36.01 s |

Timing covers the native interpreter's structural scan, bank setup,
execution and final checks. Transaction construction, 4HALF decoding,
leaf authentication, signing and C compilation happen outside the timer.
The harness checks the committed spent output and computes the actual
transaction digest before calling the VM. All SQIsign field, isogeny and
SHAKE computations execute in RegScript. Instruction translation and
software guest-memory access contribute to the measured time. Increasing
the transaction locktime by one caused rejection after 4,072,606,557 ticks.
Flipping the low bit of the first response scalar caused rejection after
1,724,421,824 ticks. Both checks kept the original public key.

The isolated runner widens the native meter and supplies an explicit
benchmark balance. The checked-in fixture consumes 254.54 times the
16,000,000 ticks available to a block under the current rules. Its leaf
header declares the maximum ordinary reservation. The default benchmark
limit is ten billion ticks.

```sh
python3 demo/sqisign/benchmark.py
python3 demo/sqisign/benchmark.py --ticks 10000000000 --checks --export build/sqisign/spend
```

The first command uses the shipped signed fixture and builds the C
runner locally. The second also checks two mutations and the current
block cap. It writes `sqisign.reg`, `sqisign.regbin` and `sqisign.tx`.
Exporting the assembly uses the playground disassembler and needs Node.js.
To regenerate from source, install LLVM Clang with RISC-V support, LLD,
LLVM objdump, CMake and the dependencies for the native reference signer.
Set `CLANG` and `LLVM_OBJDUMP` if the LLVM tools have nonstandard names.
Compiler versions can change the emitted program and hence its signing
digest. The shipped fixture was generated using Homebrew LLVM 21.1.8.

```sh
git clone --depth 1 --branch nist-v3 https://github.com/SQISign/the-sqisign.git build/the-sqisign
python3 demo/sqisign/benchmark.py --rebuild-from build/the-sqisign
```

[Signed fixture](rv_fixture/spend.json) · [Upstream attribution](rv_fixture/NOTICE) ·
[Guest build](rv_image/README.md) · [RegScript translation](rv_leaf.py) ·
[Benchmark entry point](benchmark.py)

## One leaf per challenge prefix

A signer can commit to a subtree of specialized verifiers, sign once,
then let the signature choose the leaf. In this Level I example the low
byte of the challenge selected leaf `0x66`. Over the same signature and
digest, the specialized verifier saved **141,752,535 ticks**. It still
used **238 times** the block budget.

| Full translated verifier | VM ticks | Dispatches |
|---|---:|---:|
| Original challenge computation, supplied digest | 3,948,518,332 | 2,133,669,413 |
| Committed checkpoint, ancestor digest computed in the VM | 3,806,765,797 | 2,056,946,044 |

Across four runs on an arm64 Mac, the specialized leaf took 35.73–48.34
seconds (median 37.88) and the original took 33.94–38.97 seconds
(median 38.04). Timing variation exceeded the difference in medians.
The timer covers the same VM stages as the complete replay above. The
comparison supplies the original verifier with the signed ancestor
digest so both programs check identical response data.

For each byte `a`, write the challenge as `a + 256h`. Starting from the
fixed public key's basis, compute four degree-four isogenies offline.
Each leaf commits to `a`, the resulting curve coefficient, and the three
x coordinates of the images of `P + [a]Q`, `[256]Q`, and their difference.
The leaf checks the challenge's low byte, resumes the ladder with `h`,
and evaluates the remaining 122 steps of the 130-step chain. The
response and final challenge checks run in the translated verifier.
The harness compares the challenge curves for all 256 low bytes against
the pinned reference with the high bits held fixed.
[Checkpoint construction](ancestor_checkpoint.py) · [Resumed computation](ancestor_challenge.inc)

```text
SIGHASH_ANCESTOR_DEPTH_N r0 8;
```

The depth-eight ancestor covers 256 leaves. A second subtree permutes
the same leaves under a different commitment so the experiment can try
the identical program and signature there. The reported 289-byte control
block includes that ninth sibling. The digest operation uses the first
eight siblings and costs 50 ticks including dispatch. The wrong-prefix
sibling, the second subtree and a changed transaction locktime all fail.
[Ancestor digest](../../register-script.md#op-sighash-ancestor)

The selected program is 317,259 bytes decoded and 48,591 bytes with
the 4HALF tag. With the 200-byte signature, control block and framing,
the witness is **49,088 bytes** compressed or **317,758 bytes** raw.
The compressed witness grew by 859 bytes relative to the original
depth-one fixture above.

Use the same pinned checkout and toolchain as the complete replay.
The default run signs and checks the selected leaf and wrong prefix.
`--checks` adds the block limit, other subtree and locktime cases.
`--compare` times the original verifier. The export includes the chosen
`sqisign.reg`, the signed transaction and the inputs for a standalone replay.

```sh
python3 demo/sqisign/ancestor_spend.py build/the-sqisign \
  --export build/sqisign/ancestor/spend --checks --compare

spend=build/sqisign/ancestor/spend
python3 demo/sqisign/rv_runner.py "$spend/program.bin" "$spend/signature.bin" \
  --tx "$spend/context.bin" "$spend/control.bin" --ticks 10000000000
```

## Direct-port work estimate

A direct RegScript port of the NIST v3 reference verifier's six-limb
schoolbook arithmetic would exhaust a block's 16,000,000 ticks on a
valid signature. The following counts come from running the 64-bit
`ref` implementation on `p324_3` known-answer vector zero with signing
disabled. They include field operations inside inversions and basis
recovery. The three operations in the estimate below already cost at
least **17,857,767 ticks**.

| Reference operation | Calls | Minimum ticks charged per call in this port | Subtotal |
|---|---:|---:|---:|
| `modmul` | 160,161 | 97 | 15,535,617 |
| `modadd` | 190,220 | 6 | 1,141,320 |
| `modsub` | 196,805 | 6 | 1,180,830 |

Each `modmul` combines 36 limb products across 11 output columns,
using 36 word multiplies and at least 25 word additions. Each VM
multiply costs two ticks, including dispatch. Each addition costs at
least one. Each six-limb addition or subtraction requires at least six
word operations. The estimate excludes carrying, reduction, 3,245
separate `modsqr` calls, all bank and control operations, and the rest
of the verifier. It applies to translating this operation sequence.
A different field algorithm or verification strategy needs its own
measurement. [Reference field routines](https://github.com/SQISign/the-sqisign/blob/6d017708db403bf83977fa70770fc4f7f9e9ff21/src/gf/ref/p324_3/fp_p324_3_64.inc)

A 200-byte signature, a 7,882-byte program item and a 33-byte control
block occupy 8,121 serialized witness bytes. This yields 33,140 ticks
with the default contribution for one input. An explicit reservation
can buy more work up to the block cap. 4HALF changes the physical size
and default contribution. REPEAT, BATCH and ROUTINE allow many field
operations to share code while charging each executed operation.
[Register Script work accounting](../../register-script.md#work-accounting)

## Reproduce the counts

Use the pinned [NIST v3 checkout](https://github.com/SQISign/the-sqisign/tree/6d017708db403bf83977fa70770fc4f7f9e9ff21)
on a 64-bit host with CMake, Clang and the matching llvm-profdata.
Start in the checkout root. The KAT binary opens the checked-in vectors
relative to its working directory.

```sh
sqi_build=$(mktemp -d)
cmake -S . -B "$sqi_build" -DCMAKE_BUILD_TYPE=Release -DSQISIGN_BUILD_TYPE=ref \
  -DENABLE_SIGN=OFF -DCMAKE_C_COMPILER=clang -DCMAKE_C_FLAGS=-fprofile-instr-generate
cmake --build "$sqi_build" --target sqisign_test_kat_p324_3 --parallel
(cd src/gf && LLVM_PROFILE_FILE="$sqi_build/verify.profraw" "$sqi_build/test/sqisign_test_kat_p324_3" 0)
llvm-profdata show --all-functions --counts "$sqi_build/verify.profraw" | \
  rg -A3 'fp_p324_3.c:(modmul|modadd|modsub|modsqr):'
```

## Executed RegScript components

These programs run on the declared-bank VM with the full Level I prime
and an explicit compute reservation. Sizes include the input/output check
harness and the routine directory. The tagged size includes the selector.
The programs share field routines, so adding the rows would double-count
code. Each harness checks its own inputs and outputs. Only a complete
signature verifier could authorize a spend.

| Operation | Schedule | Raw program B | Tagged 4HALF B | Executed ticks |
|---|---|---:|---:|---:|
| Base-field Montgomery product | Nested REPEAT | 251 | 221 | up to 1,906 over 80 cases |
| Normalized projective x-coordinate doubling over Fp² | CALL | 1,204 | 576 | 37,607 |
| Same doubling | BATCH | 881 | 431 | 37,573 |
| Construct a degree-four isogeny and evaluate it on one point | CALL | 2,194 | 956 | 92,335 |
| Same isogeny and evaluation | BATCH | 1,253 | 544 | 92,229 |
| SHAKE256 challenge over the key, commitment coefficient and 32-byte digest | BATCH | 1,118 | 375 | 51,753 |

Both curve schedules use the same modular arithmetic. The CALL schedule
loads two named array entries per operation and stores each result at a
literal index. The BATCH schedule advances two read cursors and appends
results in order. Using a bank sized to the oldest live operand and omitting destination
indices saves 412 tagged bytes
on the isogeny example. Its execution still costs 92,229 ticks.

The curve fixture records the first doubling and first four-isogeny in the
reference verifier's challenge chain for KAT zero. Each coordinate has the
reference library's 82-byte `fp2_encode` representation. For the doubling,
`dx,dz` are the input, `a24` the normalized curve constant, and `ex,ez`
the result. For the isogeny, `kx,kz` generate the kernel, `qx,qz` are the
first point to transport, `bx,bz` are the codomain constants, and `rx,rz`
are the transported point. The harness converts these coordinates to the
VM's Montgomery representation, executes the formulas, checks both output
coordinates, and rejects an altered result. The signature-level kernel
validation and basis reconstruction would have to precede these formulas
in a verifier. [Pinned challenge-chain implementation](https://github.com/SQISign/the-sqisign/blob/6d017708db403bf83977fa70770fc4f7f9e9ff21/src/ec/ref/lvlx/isog.c)

From the repository root, run the three component replays using these commands.

```sh
python3 demo/sqisign/field_mul.py
python3 demo/sqisign/kummer.py
PYTHONPATH=demo python3 -m sqisign.shake_check
```
