#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CTimelock:c +RegScript.COperand:c
lean_include="$(lean --print-prefix)/include"
for mode in P_ABS_HEIGHT P_ABS_TIME P_REL_BLOCKS P_REL_TIME512; do
    cbmc --64 --z3 --no-malloc-may-fail --unwind 10 --unwinding-assertions \
        --slice-formula --drop-unused-functions -DCHECK_MODE="$mode" -I "$lean_include" \
        ../interpreter/proofs/timelock.c ../interpreter/workspace.c \
        .lake/build/ir/RegScript/CTimelock.c .lake/build/ir/RegScript/COperand.c
done
