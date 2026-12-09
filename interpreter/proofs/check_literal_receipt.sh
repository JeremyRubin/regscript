#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

lake build +RegScript.CLiteralReceipt:c
lake env lean --run ../interpreter/proofs/LiteralReceipt.lean > "$out/literal_receipt.h"

mode=${1:-kernel}
set -- -I "$out" -I "$(lean --print-prefix)/include" ../interpreter/proofs/literal_receipt.c \
    ../interpreter/verify.c ../interpreter/workspace.c ../interpreter/memory.c \
    ../interpreter/values.c ../interpreter/policy.c ../interpreter/hash.c .lake/build/ir/RegScript/CLiteralReceipt.c
case "$mode" in
    --other-lengths)
        goto-cc -DOTHER_LENGTHS "$@" ../interpreter/proofs/two_opcode_steps.c -o "$out/literal"
        goto-instrument --replace-calls walk_step:checked_receipt_step "$out/literal" "$out/checked"
        cbmc --64 --z3 --no-malloc-may-fail --unsigned-overflow-check --unwind 5 \
            --unwinding-assertions --slice-formula --drop-unused-functions "$out/checked"
        exit
        ;;
    kernel) ;;
    *) echo "Usage: $0 [--other-lengths]" >&2; exit 2 ;;
esac

# A fixed physical length in each refutation lets CBMC simplify the work budget.
for depth in 0 1; do
    echo "Checking literal receipt at depth $depth"
    cbmc -DLITERAL_DEPTH_ONE="$depth" --64 --no-malloc-may-fail --unsigned-overflow-check --unwind 5 \
        --unwinding-assertions --slice-formula --drop-unused-functions --dimacs \
        --outfile "$out/formula.cnf" "$@"

    solver="$(lean --print-prefix)/bin/cadical"
    status=0
    "$solver" -q --lrat --no-binary "$out/formula.cnf" "$out/proof.lrat" > "$out/solver.log" || status=$?
    if [ "$status" -ne 20 ]; then
        echo "Expected an UNSAT certificate, solver exit $status" >&2
        exit 1
    fi
    python3 ../interpreter/proofs/rup_to_lean.py "$out/formula.cnf" "$out/proof.lrat" "$out/Refutation.lean"
    lake env lean "$out/Refutation.lean"
done
