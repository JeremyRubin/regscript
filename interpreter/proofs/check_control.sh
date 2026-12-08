#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CControl:c
cbmc --64 --z3 --unwinding-assertions --slice-formula --drop-unused-functions \
    --unsigned-overflow-check -I "$(lean --print-prefix)/include" \
    ../interpreter/proofs/control.c .lake/build/ir/RegScript/CControl.c
