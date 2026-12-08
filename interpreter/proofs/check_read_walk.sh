#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
lake build +RegScript.CRead:c
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
goto-cc -I "$(lean --print-prefix)/include" ../interpreter/proofs/read_walk.c \
    ../interpreter/workspace.c ../interpreter/memory.c ../interpreter/values.c \
    ../interpreter/policy.c ../interpreter/hash.c \
    .lake/build/ir/RegScript/CRead.c -o "$out/read"
# Only the real READ, its count reader and its resident cell writer may run.
# Fail-closed call assertions keep unrelated opcode loops out of the proof.
model="$out/read"
for handler in enter_repeat enter_branch scan_policy rs_policy_op signature_site \
    rs_hash_op slice join_bits join digits sum_abs verify_equal sighash; do
    goto-instrument --splice-call "$handler,other_family" "$model" "$out/$handler"
    model="$out/$handler"
done
cbmc --64 --object-bits 12 --z3 --unsigned-overflow-check --no-malloc-may-fail --unwind 4 \
    --unwinding-assertions --slice-formula --drop-unused-functions "$model"
