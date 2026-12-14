#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CPolicyStack:c
lean_include="$(lean --print-prefix)/include"
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
for kind in P_PEEK P_TAKE P_TOALT P_FROMALT; do
    shift_flag=
    if [ "$kind" = P_TAKE ]; then shift_flag=-DINDEXED_TAKE; fi
    goto-cc -DCHECK_OP="$kind" $shift_flag -I "$lean_include" ../interpreter/proofs/policy_stack.c \
        ../interpreter/workspace.c .lake/build/ir/RegScript/CPolicyStack.c -o "$proof_dir/handler"
    goto-instrument --replace-calls numeric_operand:decoded_index "$proof_dir/handler" "$proof_dir/checked"
    cbmc --64 --z3 --no-malloc-may-fail --unwind 4 --unwinding-assertions \
        --slice-formula --drop-unused-functions "$proof_dir/checked"
done
