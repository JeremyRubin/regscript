#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CSigSite:c +RegScript.COperand:c
for mode in 0 1 2; do
    cbmc --64 --z3 --unwind 14 --unwinding-assertions --slice-formula --drop-unused-functions \
        --no-malloc-may-fail --unsigned-overflow-check -DSITE_MODE="$mode" \
        -I "$(lean --print-prefix)/include" ../interpreter/proofs/sigsite.c \
        ../interpreter/memory.c ../interpreter/workspace.c .lake/build/ir/RegScript/CSigSite.c \
        .lake/build/ir/RegScript/COperand.c
done
