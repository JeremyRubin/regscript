# SQIsign Level I verification work

The complete SQIsign replay accepts a signed transaction, but takes
more than four billion RegScript ticks. The current block budget is
16 million ticks. These experiments measure the full replay and ask
how much work the verifier could save by writing its field arithmetic
and point operations directly in RegScript.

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
1,554 dual-domain maps. Counting just the unavoidable arithmetic within
our six-limb point-map routines gives **at least 17,763,064 ticks**, already
above the 16,000,000-tick block budget. That bound applies to these formulas
and routines. A different field representation, arithmetic algorithm or
verification strategy can change it. [Counts and derivation](native_profile.md#work-floor-for-the-six-limb-theta-point-maps)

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

The multiply-only candidate beats the stock schedule on this point if
its arithmetic costs **under 418 ticks per multiplication**. Fitting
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
