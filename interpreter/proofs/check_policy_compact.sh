#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CPolicyCompact:c
lean_include="$(lean --print-prefix)/include"
for kind in P_CONST P_ARG; do
    cbmc --64 --z3 --no-malloc-may-fail --unsigned-overflow-check --unwind 10 \
        --unwinding-assertions --slice-formula --drop-unused-functions -DCHECK_OP="$kind" \
        -I "$lean_include" ../interpreter/proofs/policy_compact.c ../interpreter/policy.c \
        .lake/build/ir/RegScript/CPolicyCompact.c
done
