#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CSpan:c
cbmc --64 --z3 --no-malloc-may-fail --unsigned-overflow-check --unwinding-assertions \
    --slice-formula --drop-unused-functions -I "$(lean --print-prefix)/include" \
    ../interpreter/proofs/span.c ../interpreter/memory.c .lake/build/ir/RegScript/CSpan.c
