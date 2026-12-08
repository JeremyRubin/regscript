#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CDebit:c
cbmc --64 --unsigned-overflow-check --unwinding-assertions --drop-unused-functions \
    -I "$(lean --print-prefix)/include" ../interpreter/proofs/debit.c .lake/build/ir/RegScript/CDebit.c
