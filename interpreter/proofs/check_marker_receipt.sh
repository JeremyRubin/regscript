#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
lake build +RegScript.CEnvelope:c +RegScript.CMarker:c
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
goto-cc -I "$(lean --print-prefix)/include" ../interpreter/proofs/marker_receipt.c \
    ../interpreter/verify.c ../interpreter/workspace.c ../interpreter/memory.c \
    ../interpreter/values.c ../interpreter/policy.c ../interpreter/hash.c \
    .lake/build/ir/RegScript/CEnvelope.c .lake/build/ir/RegScript/CMarker.c -o "$out/marker"
goto-instrument --splice-call rs_byte,unreachable_operand_read "$out/marker" "$out/entry"
cbmc --64 --unsigned-overflow-check --no-malloc-may-fail --unwind 5 \
    --unwindset walk.0:2 --unwinding-assertions --slice-formula --drop-unused-functions "$out/entry"
