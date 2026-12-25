# Comparing the C interpreter with the Lean VM

## Current release

For the `0xda` leaf, both C entry point models agree with the
executable specification on whether a spend passes, the budget it leaves,
and each work counter. The [resident theorem](../../lean/RegScript/BaseModeProof.lean)
uses the [compact Zstd entry proof](../../lean/RegScript/ZstdABI.lean)
to compare the C decoder model with the executable Lean decoder.
Clang supplies the function bodies checked against the reviewed
declarations. The mapping to Lean operations is handwritten.
For scheduled items the [combined proof](../../lean/RegScript/Scheduled.lean)
adds host validation of the VM's execution reads. The C verifier
itself still takes resident bytes.
CI checks `RegScript.Release` with the Lean kernel,
checks the generated curve kernels, and replays the published examples
in both verifiers.
[Proof targets and assumptions](../../lean/README.md#coverage-of-the-current-release) ·
[Reviewing the C to Lean correspondence](../../lean/PROOF_TRUST.md) ·
[Native checks](../README.md#building-and-testing)

Policy kind `0x03` is unassigned and triggers structural SUCCESS.
NOT, VERIFY, BOOLAND and BOOLOR treat any nonzero byte as true.

The [curve kernel harness](curve_extraction.c) checks the generated C
kernels and the [extraction script](check_curve_extraction.sh) compares
them with the Lean compiler output. The [Wide REPEAT harness](widerepeat.c)
belongs to the [separate extension proposal](../../register-script-widerepeat.md).

## Historical opcode coverage

The earlier interpreters had different instruction encodings, memory
models and receipts. Run each suite from its own checkout so that its
specification, verifier, symbolic harnesses and inputs agree.

- The [flat-leaf checks at `6a733798`](https://github.com/JeremyRubin/regscript/tree/6a7337985f23d0e1b975a54a7aa93aa19fca4c2d/interpreter/proofs)
  include the two-instruction literal and SIGHASH templates. The latter
  covers every operand byte at control depths zero and one.
- The [opcode suite at `e93dc658`](https://github.com/JeremyRubin/regscript/tree/e93dc658776461b385918cf1ee5e535a7bd10746/interpreter/proofs)
  covers 51 assigned operations, including the former TRUTH instruction,
  and uses the earlier SIGSITE rules.

For example, the SIGHASH template uses Lean, CBMC and its GOTO tools.

```sh
git worktree add --detach build/flat-verifier 6a7337985f23d0e1b975a54a7aa93aa19fca4c2d
cd build/flat-verifier
sh interpreter/proofs/check_sighash_receipt.sh
```
