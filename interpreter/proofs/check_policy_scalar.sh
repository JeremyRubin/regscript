#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CPolicyScalar:c
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
lean_include="$(lean --print-prefix)/include"
for kind in P_TRUTH P_NOT P_BOOLAND P_BOOLOR P_VERIFY P_EQUAL P_SIZE P_DEPTH P_MOVE; do
    goto-cc -DCHECK_OP="$kind" -I "$lean_include" ../interpreter/proofs/policy_scalar.c \
        ../interpreter/policy.c .lake/build/ir/RegScript/CPolicyScalar.c -o "$proof_dir/handler"
    goto-instrument --loop-contracts-file ../interpreter/proofs/policy_truth_loop.json \
        --apply-loop-contracts "$proof_dir/handler" "$proof_dir/checked"
    cbmc --64 --z3 --unsigned-overflow-check --unwind 12 --unwinding-assertions \
        --slice-formula --drop-unused-functions "$proof_dir/checked"
done
