#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CHeader:c +RegScript.CPolicyFrame:c +RegScript.CScanBase:c +RegScript.CSpan:c
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
goto-cc -I "$(lean --print-prefix)/include" ../interpreter/proofs/scan_header.c \
    ../interpreter/memory.c .lake/build/ir/RegScript/CHeader.c \
    .lake/build/ir/RegScript/CPolicyFrame.c .lake/build/ir/RegScript/CScanBase.c \
    .lake/build/ir/RegScript/CSpan.c -o "$out/header"
goto-instrument --replace-calls rs_compact:scan_compact_checked "$out/header" "$out/checked"
cbmc --64 --z3 --unwind 2 --unwinding-assertions --no-malloc-may-fail \
    --slice-formula --drop-unused-functions "$out/checked"
