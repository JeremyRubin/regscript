#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
goto-cc -Dmalloc=observe_malloc -Drealloc=observe_realloc -c ../workspace.c -o "$out/workspace"
goto-cc overflow.c "$out/workspace" -o "$out/native"
goto-instrument --loop-contracts-file overflow_loop.json --apply-loop-contracts "$out/native" "$out/checked"
cbmc --64 --no-array-field-sensitivity --malloc-may-fail --malloc-fail-null --unsigned-overflow-check \
    --unwind 3 --unwinding-assertions --slice-formula --drop-unused-functions "$out/checked"
