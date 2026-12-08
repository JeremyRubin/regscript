#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CValueSegments
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
goto-cc ../interpreter/proofs/segments.c -o "$proof_dir/handler"
goto-instrument --replace-calls read_cell:observe_read --replace-calls rs_source:observe_source \
    "$proof_dir/handler" "$proof_dir/resolved"
goto-instrument --loop-contracts-file ../interpreter/proofs/segment_group_loop.json \
    --apply-loop-contracts "$proof_dir/resolved" "$proof_dir/checked"
cbmc --64 --z3 --unwind 3 --unwinding-assertions --unsigned-overflow-check \
    --slice-formula --drop-unused-functions "$proof_dir/checked"
