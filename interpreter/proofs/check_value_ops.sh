#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
lake build +RegScript.CValueFields:c
cbmc --64 --z3 --unsigned-overflow-check --unwinding-assertions \
    --slice-formula --drop-unused-functions -I "$(lean --print-prefix)/include" \
    ../interpreter/proofs/value_ops_field.c .lake/build/ir/RegScript/CValueFields.c
