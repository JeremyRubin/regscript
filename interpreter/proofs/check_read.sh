#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
lake build +RegScript.CRead:c
cbmc --64 --z3 --no-malloc-may-fail --unsigned-overflow-check \
    --unwind 4 --unwinding-assertions --slice-formula --drop-unused-functions \
    -I "$(lean --print-prefix)/include" ../interpreter/proofs/read.c \
    ../interpreter/memory.c ../interpreter/values.c ../interpreter/workspace.c \
    ../interpreter/hash.c .lake/build/ir/RegScript/CRead.c
