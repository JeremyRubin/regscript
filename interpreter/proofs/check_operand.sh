#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.COperand:c
cbmc --64 --z3 --no-malloc-may-fail --unsigned-overflow-check \
    --unwind 4 --unwinding-assertions --slice-formula --drop-unused-functions \
    -I "$(lean --print-prefix)/include" ../interpreter/proofs/operand.c ../interpreter/memory.c \
    ../interpreter/workspace.c .lake/build/ir/RegScript/COperand.c
