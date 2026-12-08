#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CHashRounds:c
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
goto-cc -I "$(lean --print-prefix)/include" ../interpreter/proofs/hash_ops_vector.c \
    ../interpreter/hash.c .lake/build/ir/RegScript/CHashRounds.c -o "$proof_dir/handler"
goto-instrument --loop-contracts-file ../interpreter/proofs/hash_vector_loop.json \
    --apply-loop-contracts "$proof_dir/handler" "$proof_dir/checked"
cbmc --64 --unwind 65 --unwinding-assertions --unsigned-overflow-check \
    --slice-formula --drop-unused-functions "$proof_dir/checked"
