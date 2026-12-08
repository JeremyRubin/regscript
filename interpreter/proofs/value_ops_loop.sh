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
    .lake/build/ir/RegScript/CValueOps.c \
    -o "$proof_dir/handler.gb"
model="$proof_dir/handler.gb"
if [ "$op" = OP_DIGITS ]; then
    goto-instrument --replace-calls field:digit_field "$model" "$proof_dir/digits.gb"
    model="$proof_dir/digits.gb"
fi
goto-instrument --apply-loop-contracts --loop-contracts-file "../interpreter/proofs/$contract" \
    "$model" "$proof_dir/induction.gb"
cbmc --64 --z3 --unsigned-overflow-check --unwind "$unwind" --unwinding-assertions \
    --slice-formula --drop-unused-functions "$proof_dir/induction.gb"
