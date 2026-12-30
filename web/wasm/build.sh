#!/bin/sh
# Build the same C interpreter used by the native conformance runner.
set -eu
out=${1:?usage: build.sh OUTPUT.wasm}
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
core="$src/../../interpreter"
cc=${WASM_CC:-clang}
if ! "$cc" --print-targets | grep -q 'wasm32'; then
    if [ -z "${WASM_CC:-}" ] && command -v brew >/dev/null; then
        cc="$(brew --prefix llvm)/bin/clang"
    fi
fi
mkdir -p "$(dirname -- "$out")"
"$cc" --target=wasm32-unknown-unknown -std=c11 -DRS_STEP_DEBUG -DRS_EXTENSIONS -Oz -ffreestanding -fno-builtin \
    -Wall -Wextra -Wpedantic -Werror -nostdlib -I"$src/include" -I"$core" \
    "$src/bridge.c" "$src/debug.c" "$core/sha256.c" "$core/extensions.c" "$src/freestanding.c" \
    "$core/verify.c" "$core/workspace.c" "$core/memory.c" "$core/values.c" \
    "$core/policy.c" "$core/hash.c" "$core/pages.c" "$core/host.c" -Wl,--no-entry -Wl,--strip-all \
    -Wl,--export-memory -Wl,--export=play_run -Wl,--export=play_result \
    -Wl,--export=play_debug -Wl,--export=play_normal_exit -Wl,--export=play_snapshot -Wl,--export=play_input -Wl,--export=play_lengths -o "$out"
