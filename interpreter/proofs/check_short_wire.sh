#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CShortWire:c
cbmc --64 --z3 --unwind 4 --unwinding-assertions --unsigned-overflow-check \
    --slice-formula --drop-unused-functions -I "$(lean --print-prefix)/include" \
    ../interpreter/proofs/short_wire.c ../interpreter/memory.c .lake/build/ir/RegScript/CShortWire.c
