#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CScanBase:c
cbmc --64 --z3 --unwind 4 --unwinding-assertions --slice-formula --drop-unused-functions \
    --no-malloc-may-fail --unsigned-overflow-check -I "$(lean --print-prefix)/include" \
    ../interpreter/proofs/scan_base.c ../interpreter/memory.c .lake/build/ir/RegScript/CScanBase.c
