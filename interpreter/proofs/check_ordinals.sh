#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
lake build RegScript.COrdinals
lake env lean --run ../interpreter/proofs/Ordinals.lean > "$proof_dir/ordinals.h"

cd ../interpreter
set -- -I "$proof_dir" proofs/ordinals.c verify.c workspace.c memory.c values.c policy.c hash.c
cc -std=c11 "$@" -o "$proof_dir/ordinals"
"$proof_dir/ordinals"
# goto-cc uses the native preprocessor. Select the symbolic harness so
# the stream length and every byte of the allocation remain arbitrary.
goto-cc -D__CPROVER__ "$@" proofs/ordinal_steps.c -o "$proof_dir/walk"
goto-instrument --replace-calls walk_step:ordinal_step "$proof_dir/walk" "$proof_dir/checked"
cbmc --64 --z3 --no-malloc-may-fail --unsigned-overflow-check --unwind 12 \
    --unwinding-assertions --slice-formula --drop-unused-functions "$proof_dir/checked"
