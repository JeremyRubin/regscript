#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.COperand:c
for width in 32 RS_VALUE_BYTES; do
    cbmc -DPROOF_INLINE_WIDTH="$width" --64 --z3 --no-array-field-sensitivity --unwind 4 --unwinding-assertions \
        --no-malloc-may-fail --unsigned-overflow-check --slice-formula --drop-unused-functions \
        -I "$(lean --print-prefix)/include" ../interpreter/proofs/operand_sequence.c \
        ../interpreter/memory.c ../interpreter/workspace.c .lake/build/ir/RegScript/COperand.c
done
