#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CCurveOps:c
for op in CHECK_SCHNORR CHECK_LOADCURVE; do
    cbmc --64 "-D$op" --unsigned-overflow-check --unwind 12 \
        --unwinding-assertions --slice-formula --drop-unused-functions \
        -I "$(lean --print-prefix)/include" ../interpreter/proofs/hash_ops_curve.c \
        ../interpreter/policy.c .lake/build/ir/RegScript/CCurveOps.c
done
