#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
lake build +RegScript.CValueFields:c +RegScript.CValueEqual:c +RegScript.CValueJoinBits:c \
    +RegScript.CValueOps:c +RegScript.CValueSlice +RegScript.CValueJoin +RegScript.CValueSegments
lean_include="$(lean --print-prefix)/include"
cbmc --64 --z3 --unsigned-overflow-check --unwinding-assertions \
    --slice-formula --drop-unused-functions -I "$lean_include" \
    ../interpreter/proofs/value_ops_field.c .lake/build/ir/RegScript/CValueFields.c
cbmc --64 --z3 --unsigned-overflow-check --unwind 2 --unwinding-assertions \
    --slice-formula --drop-unused-functions -I "$lean_include" \
    ../interpreter/proofs/value_ops_equal.c ../interpreter/memory.c .lake/build/ir/RegScript/CValueEqual.c
cbmc --64 --z3 --unsigned-overflow-check --unwind 10 --unwinding-assertions \
    --slice-formula --drop-unused-functions -I "$lean_include" \
    ../interpreter/proofs/value_ops_join_bits.c ../interpreter/memory.c .lake/build/ir/RegScript/CValueJoinBits.c
sh ../interpreter/proofs/value_ops_loop.sh OP_DIGITS value_ops_digits.json 2
sh ../interpreter/proofs/value_ops_loop.sh OP_SUM_ABS value_ops_sum.json 10
python3 ../interpreter/proofs/value_ops_geometry.py slice
python3 ../interpreter/proofs/value_ops_geometry.py join
