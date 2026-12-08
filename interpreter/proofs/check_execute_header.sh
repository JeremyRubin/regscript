#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CHeader:c +RegScript.CPolicyFrame:c
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
goto-cc -I "$(lean --print-prefix)/include" ../interpreter/proofs/execute_header.c \
    ../interpreter/memory.c .lake/build/ir/RegScript/CHeader.c \
    .lake/build/ir/RegScript/CPolicyFrame.c -o "$out/header"
goto-instrument --replace-calls signature_site:route_site "$out/header" "$out/checked"
model="$out/checked"
for handler in enter_repeat rs_compact; do
    goto-instrument --splice-call "$handler,unexpected_control" "$model" "$out/$handler"
    model="$out/$handler"
done
cbmc --64 --z3 --no-array-field-sensitivity --unwind 3 --unwinding-assertions --no-malloc-may-fail \
    --unsigned-overflow-check --slice-formula --drop-unused-functions "$model"
