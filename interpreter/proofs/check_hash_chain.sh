#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CHashRounds
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
goto-cc ../interpreter/proofs/hash_ops_chain.c -o "$proof_dir/handler"
goto-instrument --loop-contracts-file ../interpreter/proofs/hash_chain_loop.json \
    --apply-loop-contracts "$proof_dir/handler" "$proof_dir/checked"
cbmc --64 --z3 --unwind 3 --unwinding-assertions --unsigned-overflow-check \
    --slice-formula --drop-unused-functions "$proof_dir/checked"
