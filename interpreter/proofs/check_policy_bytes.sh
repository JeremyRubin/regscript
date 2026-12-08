#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CPolicyBytes:c
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
lean_include="$(lean --print-prefix)/include"
for kind in P_XOR P_AND P_OR P_INVERT P_BYTEREV; do
    goto-cc -DCHECK_OP="$kind" -I "$lean_include" ../interpreter/proofs/policy_bytes.c \
        ../interpreter/policy.c .lake/build/ir/RegScript/CPolicyBytes.c -o "$proof_dir/handler"
    goto-instrument --loop-contracts-file ../interpreter/proofs/policy_byte_loops.json \
        --apply-loop-contracts "$proof_dir/handler" "$proof_dir/checked"
    cbmc --64 --z3 --unsigned-overflow-check --unwind 4 --unwinding-assertions \
        --slice-formula --drop-unused-functions "$proof_dir/checked"
done
