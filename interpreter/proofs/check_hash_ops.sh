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
# Each populated cache row is its own fixed C subarray. The final case
# covers all remaining flag bytes symbolically.
for flag in 0 1 2 3 129 130 131; do
    check -DCHECK_SIGHASH "-DCACHE_FLAG=$flag"
done
check -DCHECK_SIGHASH
