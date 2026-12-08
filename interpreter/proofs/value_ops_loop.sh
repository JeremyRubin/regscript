#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
op=$1
contract=$2
unwind=$3
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
goto-cc --64 "-DVALUE_OP=$op" -I "$(lean --print-prefix)/include" \
    ../interpreter/proofs/value_ops.c ../interpreter/memory.c \
    .lake/build/ir/RegScript/CValueFields.c .lake/build/ir/RegScript/CValueOps.c \
    -o "$proof_dir/handler.gb"
goto-instrument --apply-loop-contracts --loop-contracts-file "../interpreter/proofs/$contract" \
    "$proof_dir/handler.gb" "$proof_dir/induction.gb"
cbmc --64 --z3 --unsigned-overflow-check --unwind "$unwind" --unwinding-assertions \
    --slice-formula --drop-unused-functions "$proof_dir/induction.gb"
