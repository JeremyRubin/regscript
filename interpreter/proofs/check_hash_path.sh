#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CHashRounds
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
goto-cc ../interpreter/proofs/hash_ops_path.c ../interpreter/hash.c -o "$proof_dir/handler"
goto-instrument --replace-calls path_blocks:resolved_path_blocks --replace-calls path_work:resolved_path_work \
    "$proof_dir/handler" "$proof_dir/resolved"
goto-instrument --unwindset put_be.0:9 --unwinding-assertions "$proof_dir/resolved" "$proof_dir/width"
goto-instrument --loop-contracts-file ../interpreter/proofs/hash_path_loop.json \
    --apply-loop-contracts "$proof_dir/width" "$proof_dir/checked"
cbmc --64 --no-array-field-sensitivity --unwind 9 --unwinding-assertions --unsigned-overflow-check \
    --slice-formula --drop-unused-functions "$proof_dir/checked"
