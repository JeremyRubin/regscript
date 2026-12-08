#!/bin/sh
set -eu

cd "$(dirname "$0")/../../lean"
lake build +RegScript.CRead:c +RegScript.CReadStack:c
lean_include="$(lean --print-prefix)/include"

check_read() {
    harness=$1
    shift
    cbmc --64 --z3 --no-malloc-may-fail --unsigned-overflow-check \
        --unwind 4 --unwinding-assertions --slice-formula --drop-unused-functions \
        -I "$lean_include" "../interpreter/proofs/$harness.c" \
        ../interpreter/memory.c ../interpreter/values.c ../interpreter/workspace.c \
        ../interpreter/hash.c .lake/build/ir/RegScript/CRead.c "$@"
}

check_read read
stack_oracle=.lake/build/ir/RegScript/CReadStack.c
check_read read_stack "$stack_oracle"
check_read read_stack -DREAD_STACK_FRAME "$stack_oracle"
check_read read_stack -DREAD_STACK_PAYLOAD "$stack_oracle"
