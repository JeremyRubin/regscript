#!/bin/sh
# Standalone authoring tool, built separately from register.wasm.
set -eu
out=${1:?usage: schedule.sh OUTPUT.wasm}
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
codec="$src/../../p2mr-program-compression"
cc=${WASM_CC:-clang}
if ! "$cc" --print-targets | grep -q 'wasm32'; then
    if [ -z "${WASM_CC:-}" ] && command -v brew >/dev/null; then
        cc="$(brew --prefix llvm)/bin/clang"
    fi
fi
mkdir -p "$(dirname -- "$out")"
"$cc" --target=wasm32-unknown-unknown -std=c11 -Oz -ffreestanding -fno-builtin \
    -Wall -Wextra -Wpedantic -Werror -nostdlib -I"$src/include" -I"$codec" -I"$src/../../interpreter" \
    "$src/schedule.c" "$codec/z16.c" "$src/freestanding.c" \
    -Wl,--no-entry -Wl,--strip-all -Wl,--export-memory \
    -Wl,--export=schedule_body -Wl,--export=schedule_program \
    -Wl,--export=schedule_plan -Wl,--export=schedule_check -o "$out"
cp "$codec/LICENSE" "$(dirname -- "$out")/zstd-LICENSE.txt"
