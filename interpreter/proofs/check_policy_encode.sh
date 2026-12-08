#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CPolicyEncode:c
lean_include="$(lean --print-prefix)/include"
cbmc --64 --z3 --unwind 10 --unwinding-assertions --slice-formula --drop-unused-functions \
    -I "$lean_include" ../interpreter/proofs/policy_encode.c .lake/build/ir/RegScript/CPolicyEncode.c
