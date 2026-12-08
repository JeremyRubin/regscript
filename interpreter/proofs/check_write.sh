#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CWrite:c
for mode in WRITE_VALUE WRITE_FRAME; do
    cbmc --64 --z3 --unwind 3 --unwinding-assertions --slice-formula --drop-unused-functions \
        --no-malloc-may-fail --unsigned-overflow-check -D"$mode" \
        -I "$(lean --print-prefix)/include" ../interpreter/proofs/write.c \
        ../interpreter/memory.c ../interpreter/workspace.c .lake/build/ir/RegScript/CWrite.c
done
