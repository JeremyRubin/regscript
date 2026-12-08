#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CHashRounds
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
goto-cc ../interpreter/proofs/hash_ops_chain_dispatch.c ../interpreter/hash.c -o "$proof_dir/handler"
goto-instrument --replace-calls total_length:resolved_total \
    --replace-calls digest_chain:resolved_fallback --replace-calls chain_work:resolved_chain_work "$proof_dir/handler" "$proof_dir/checked"
cbmc --64 --unwind 65 --unwinding-assertions --unsigned-overflow-check --slice-formula \
    --drop-unused-functions "$proof_dir/checked"
