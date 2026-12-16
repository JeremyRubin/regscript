# SQIsign Level I verification work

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
