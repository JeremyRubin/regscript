#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CCrypto:c
check() {
    cbmc --64 --unsigned-overflow-check --unwind 33 --unwinding-assertions \
        --slice-formula --drop-unused-functions -I "$(lean --print-prefix)/include" \
        ../interpreter/proofs/hash_ops.c ../interpreter/values.c ../interpreter/hash.c \
        ../interpreter/policy.c .lake/build/ir/RegScript/CCrypto.c "$@"
}
check
# Keep the selected C subarray concrete through operand decoding.
# Register 15 denotes the literal case in this harness.
for flag in 0 1 2 3 129 130 131; do
    for position in 0 1; do
        for source in 15 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14; do
            check -DCHECK_SIGHASH "-DCACHE_FLAG=$flag" "-DPOSITIONED=$position" "-DSOURCE_REGISTER=$source"
        done
    done
done
# All remaining flag bytes are invalid and cannot reach a cache row.
check -DCHECK_SIGHASH
