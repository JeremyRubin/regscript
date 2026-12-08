#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.NativeCells:c
cbmc --64 --unsigned-overflow-check --unwind 2 --unwinding-assertions --slice-formula \
    --drop-unused-functions -I "$(lean --print-prefix)/include" \
    ../interpreter/proofs/cell_pool.c .lake/build/ir/RegScript/NativeCells.c
