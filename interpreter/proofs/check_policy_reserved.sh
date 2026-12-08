#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build RegScript.CPolicyReserved +RegScript.CDebit:c
for kind in P_RES1 P_RES2; do
    cbmc --64 --z3 --unwind 2 --unsigned-overflow-check --unwinding-assertions --drop-unused-functions \
    -DCHECK_OP="$kind" -I "$(lean --print-prefix)/include" ../interpreter/proofs/policy_reserved.c \
    ../interpreter/policy.c ../interpreter/memory.c .lake/build/ir/RegScript/CDebit.c
done
