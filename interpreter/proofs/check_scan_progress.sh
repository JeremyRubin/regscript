#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CWalkProgress:c
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
goto-cc -I "$(lean --print-prefix)/include" ../interpreter/proofs/scan_progress.c \
    .lake/build/ir/RegScript/CWalkProgress.c -o "$out/scan"
goto-instrument --replace-calls walk_header:bounded_header "$out/scan" "$out/bounded"
cbmc --64 --unsigned-overflow-check --unwind 2 --unwinding-assertions \
    --slice-formula --drop-unused-functions "$out/bounded"
