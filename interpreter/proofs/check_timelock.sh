#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CTimelock:c
cbmc --64 --z3 --unwind 7 --unwinding-assertions --slice-formula --drop-unused-functions \
    -I "$(lean --print-prefix)/include" ../interpreter/proofs/timelock.c \
    .lake/build/ir/RegScript/CTimelock.c
