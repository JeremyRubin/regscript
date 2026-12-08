#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CPolicyArithmetic:c
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
lean_include="$(lean --print-prefix)/include"
cbmc --64 --z3 --unwind 4 --unwinding-assertions --slice-formula --drop-unused-functions \
    -I "$lean_include" ../interpreter/proofs/policy_product.c .lake/build/ir/RegScript/CPolicyArithmetic.c
for kind in P_ADD P_SUB P_NUMEQUAL P_LT P_MUL; do
    goto-cc -DCHECK_OP="$kind" -I "$lean_include" ../interpreter/proofs/policy_arithmetic.c \
        ../interpreter/policy.c .lake/build/ir/RegScript/CPolicyArithmetic.c -o "$proof_dir/handler"
    goto-instrument --replace-calls word:decoded_word --replace-calls put_word:write_word --replace-calls product_high:checked_high \
        "$proof_dir/handler" "$proof_dir/checked"
    # Policy arithmetic wraps modulo 2^64, including multiplication.
    cbmc --64 --paths lifo --z3 --unwind 4 --unwinding-assertions --slice-formula \
        --drop-unused-functions "$proof_dir/checked"
done
