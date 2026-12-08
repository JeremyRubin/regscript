#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CHashRounds:c
cbmc --64 --z3 --unsigned-overflow-check --unwind 2 --unwinding-assertions \
    --slice-formula --drop-unused-functions -I "$(lean --print-prefix)/include" \
    ../interpreter/proofs/hash_ops_cost.c .lake/build/ir/RegScript/CHashRounds.c
