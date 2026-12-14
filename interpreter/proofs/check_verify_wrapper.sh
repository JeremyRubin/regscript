#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
lake build +RegScript.CEnvelope:c +RegScript.CVerifyResult:c
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
goto-cc -I "$(lean --print-prefix)/include" ../interpreter/proofs/verify_wrapper.c \
    .lake/build/ir/RegScript/CEnvelope.c .lake/build/ir/RegScript/CVerifyResult.c -o "$out/wrapper"
goto-instrument --replace-calls walk:observe_walk \
    --replace-calls run_routines:unexpected_routine_profile \
    --replace-calls run_deque_program:unexpected_register_profile "$out/wrapper" "$out/abstract-walk"
cbmc --64 --unsigned-overflow-check --unwind 5 --unwinding-assertions \
    --slice-formula --drop-unused-functions "$out/abstract-walk"
