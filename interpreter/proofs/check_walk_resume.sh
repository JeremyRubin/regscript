#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CControl:c +RegScript.CWalkResume:c +RegScript.NativeLayoutBounds:c
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
inc=$(lean --print-prefix)/include
check () {
    pass=$1
    shift
    printf "Checking range completion for pass %s %s\n" "$pass" "$*"
    goto-cc "-DCHECK_PASS=$pass" "$@" -I "$inc" ../interpreter/proofs/walk_resume.c \
        .lake/build/ir/RegScript/CControl.c .lake/build/ir/RegScript/CWalkResume.c \
        .lake/build/ir/RegScript/NativeLayoutBounds.c -o "$out/walk"
    goto-instrument --replace-calls walk_header:unexpected_header "$out/walk" "$out/end"
    solver=
    if [ "$pass" = 2 ]; then solver=--z3; fi
    cbmc --64 $solver --unwind 2 --unwinding-assertions --slice-formula --drop-unused-functions "$out/end"
}
check 0
check 1
# Split the layout pass by the complete set of reachable nesting depths.
# Compare the two uint64 counters modulo 2^64 at arbitrary intermediate values.
for level in 0 1 2 3 4; do
    check 2 "-DLAYOUT_LEVEL=$level"
done
