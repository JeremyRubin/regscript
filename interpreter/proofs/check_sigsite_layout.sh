#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CSigSite:c
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
goto-cc -I "$(lean --print-prefix)/include" ../interpreter/proofs/sigsite_layout.c \
    ../interpreter/memory.c ../interpreter/workspace.c .lake/build/ir/RegScript/CSigSite.c -o "$out/site"
goto-instrument --replace-calls walk:site_layout "$out/site" "$out/checked"
cbmc --64 --z3 --no-malloc-may-fail --unsigned-overflow-check --unwind 4 \
    --unwinding-assertions --slice-formula --drop-unused-functions "$out/checked"
