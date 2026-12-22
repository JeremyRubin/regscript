#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CControl:c +RegScript.CWalkResume:c
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
inc=$(lean --print-prefix)/include
check () {
    pass=$1
    shift
    printf "Checking range completion for pass %s %s\n" "$pass" "$*"
    goto-cc "-DCHECK_PASS=$pass" "$@" -I "$inc" ../interpreter/proofs/walk_resume.c \
        .lake/build/ir/RegScript/CControl.c .lake/build/ir/RegScript/CWalkResume.c -o "$out/walk"
    goto-instrument --replace-calls walk_header:unexpected_header "$out/walk" "$out/end"
    cbmc --64 --unwind 2 --unwinding-assertions --slice-formula --drop-unused-functions "$out/end"
}
check 0
check 1
