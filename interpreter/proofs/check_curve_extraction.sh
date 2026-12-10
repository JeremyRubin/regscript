#!/bin/sh
set -eu
cd "$(dirname "$0")/../../lean"
llvm=$("${LLVM_CONFIG:-llvm-config}" --bindir)
prefix=$(lean --print-prefix)
proofs=../interpreter/proofs
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build +RegScript.CurveWord:c +RegScript.CurveP521:c +RegScript.CurveP521Limb:c +RegScript.CurveLimb:c

for module in CurveWord CurveP521 CurveP521Limb CurveLimb; do
    "$llvm/clang" -std=c11 -O3 -DNDEBUG -DREGSCRIPT_CURVE_ABI_ONLY \
        -I"$prefix/include" -include "$proofs/curve_extraction.c" \
        -emit-llvm -c ".lake/build/ir/RegScript/$module.c" -o "$out/$module.bc"
done

# Retain every direct callee of each release symbol. The scalar closure
# must have no global state, external target, write or indirect call.
check_scalar() {
    unit=$1
    shift
    "$llvm/llvm-extract" --recursive "$@" -S "$out/$unit.bc" -o "$out/$unit.ll"
    awk '
    /^@|^declare |[[:space:]](alloca|store|invoke|callbr|atomicrmw|cmpxchg|asm)[[:space:]]/ ||
        (/[[:space:]]call[[:space:]]/ && !/@[[:alnum:]_.$]+\(/) {
        print "Unexpected scalar LLVM IR: " $0
        failed = 1
    }
    END { exit failed }
    ' "$out/$unit.ll"
    "$llvm/clang" -O3 -c "$out/$unit.ll" -o "$out/$unit.o"
    undefined=$("$llvm/llvm-nm" --undefined-only --format=just-symbols "$out/$unit.o")
    if [ -n "$undefined" ]; then
        echo "Unexpected $unit native dependencies: $undefined" >&2
        exit 1
    fi
}
check_scalar CurveWord --func=regscript_word_on_curve --func=regscript_word_valid_domain
check_scalar CurveP521 --func=regscript_p521_limbs_canonical
check_scalar CurveP521Limb --func=regscript_p521_even_y_limb
check_scalar CurveLimb --func=regscript_limb_mul_add --func=regscript_limb_sub --func=regscript_limb_cancel
echo "The scalar export call graphs are self-contained and allocation-free."

pkg_config=${PKG_CONFIG:-pkg-config}
"$pkg_config" --cflags --libs libcrypto libsecp256k1 > "$out/crypto.rsp"
"$llvm/clang" -std=c11 -O2 "$proofs/curve_extraction.c" \
    ../interpreter/native_curve.c ../interpreter/explicit_curve.c ../interpreter/sha256.c \
    "$out/CurveWord.o" "$out/CurveP521.o" "$out/CurveP521Limb.o" \
    "@$out/crypto.rsp" -o "$out/test"
"$out/test"
