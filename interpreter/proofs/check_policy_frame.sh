#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
lake build +RegScript.CPolicyFrame:c
proof_dir=$(mktemp -d)
trap 'rm -rf "$proof_dir"' EXIT
lean_include="$(lean --print-prefix)/include"
oracle=.lake/build/ir/RegScript/CPolicyFrame.c
harness=../interpreter/proofs/policy_frame.c
cbmc --64 --z3 --unwind 10 --unwinding-assertions --slice-formula --drop-unused-functions \
    --no-malloc-may-fail -DCHECK_COMPACT -I "$lean_include" "$harness" ../interpreter/memory.c "$oracle"
goto-cc -I "$lean_include" "$harness" ../interpreter/memory.c "$oracle" -o "$proof_dir/frame"
goto-instrument --replace-calls rs_compact:frame_compact "$proof_dir/frame" "$proof_dir/checked"
cbmc --64 --z3 --unwind 4 --unwinding-assertions --slice-formula --drop-unused-functions \
    --no-malloc-may-fail "$proof_dir/checked"
