#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

lake build RegScript.CSighashReceipt +RegScript.CCrypto:c
for depth in 0 1; do
    echo "Checking SIGHASH receipt at depth $depth"
    lake env lean --run ../interpreter/proofs/SighashReceipt.lean "$depth" > "$out/sighash_receipt.h"
    goto-cc -I "$out" -I "$(lean --print-prefix)/include" ../interpreter/verify.c \
        ../interpreter/proofs/two_opcode_steps.c ../interpreter/proofs/sighash_receipt.c \
        ../interpreter/workspace.c ../interpreter/memory.c ../interpreter/policy.c \
        ../interpreter/hash.c ../interpreter/values.c .lake/build/ir/RegScript/CCrypto.c -o "$out/source"
    goto-instrument --replace-calls walk_step:checked_receipt_step "$out/source" "$out/checked"

    # Bound both byte comparisons at their full width, and both native walks at
    # two header visits plus the terminal visit. CBMC checks each loop bound.
    cbmc --arrays-uf-always --64 --object-bits 16 --external-sat-solver "$(lean --print-prefix)/bin/cadical" \
        --no-malloc-may-fail --unsigned-overflow-check --unwind 1 \
        --unwindset walk.0:3,verify_input.0:4,main.0:33,memcmp.0:33 --unwinding-assertions \
        --slice-formula --drop-unused-functions "$out/checked"
done
