#include "../curve_kernels.h"

#ifndef REGSCRIPT_CURVE_ABI_ONLY
#include "../explicit_curve.h"
#include "../generated/curve_limb.h"
#include "../native_curve.h"

#include <assert.h>
#include <openssl/bn.h>
#include <stdio.h>
#include <string.h>

#ifdef NDEBUG
#error "The differential test must be built with assertions"
#endif

typedef struct {
    uint8_t width;
    uint32_t p, a, b, x, y, n;
} Domain;

static bool equation(BN_CTX *ctx, Domain d)
{
    if (!d.p) return false;
    BN_CTX_start(ctx);
    BIGNUM *p = BN_CTX_get(ctx), *x = BN_CTX_get(ctx);
    BIGNUM *lhs = BN_CTX_get(ctx), *rhs = BN_CTX_get(ctx);
    assert(rhs && BN_set_word(p, d.p) && BN_set_word(x, d.x));
    assert(BN_set_word(lhs, d.y) && BN_sqr(lhs, lhs, ctx));
    assert(BN_sqr(rhs, x, ctx) && BN_add_word(rhs, d.a));
    assert(BN_mul(rhs, rhs, x, ctx) && BN_add_word(rhs, d.b));
    assert(BN_nnmod(lhs, lhs, p, ctx) && BN_nnmod(rhs, rhs, p, ctx));
    bool ok = BN_cmp(lhs, rhs) == 0;
    BN_CTX_end(ctx);
    return ok;
}

static bool native_domain(Domain d)
{
    if (d.width == 0 || d.width > 4) return false;
    uint8_t descriptor[1 + 6 * 4] = {d.width};
    const uint32_t fields[] = {d.p, d.a, d.b, d.x, d.y, d.n};
    for (unsigned i = 0; i < 6; ++i) {
        uint32_t word = fields[i];
        for (unsigned j = d.width; j > 0; --j) {
            descriptor[i * d.width + j] = (uint8_t)word;
            word >>= 8;
        }
        if (word) return false;
    }
    RsCurve domain = {-1, d.width, {descriptor, 1u + 6u * d.width}};
    RsNativeCurve *handle = rs_native_curve_open(&domain);
    if (!handle) return false;
    rs_native_curve_close(handle);
    return true;
}

static bool check(BN_CTX *ctx, Domain d)
{
    bool on = equation(ctx, d), valid = false;
    if (d.width >= 1 && d.width <= 4) {
        uint64_t limit = UINT64_C(1) << (8 * d.width);
        valid = d.p >= limit / 256 && d.p < limit && d.p >= 5 && (d.p & 1) &&
                d.n >= 2 && d.n < limit && d.a < d.p && d.b < d.p &&
                d.x < d.p && d.y < d.p && on;
    }
    assert(native_domain(d) == valid);
    assert(regscript_word_on_curve(d.p, d.a, d.b, d.x, d.y) == (uint8_t)on);
    assert(regscript_word_valid_domain(d.width, d.p, d.a, d.b, d.x, d.y, d.n) ==
           (uint8_t)valid);
    return valid;
}

static void encode_word(uint8_t bytes[8], uint64_t word)
{
    for (unsigned j = 0; j < 8; ++j) bytes[j] = (uint8_t)(word >> (8 * (7 - j)));
}

static void p521_limbs(const uint64_t words[9], const BIGNUM *p)
{
    uint8_t bytes[72];
    for (unsigned i = 0; i < 9; ++i) encode_word(bytes + 8 * i, words[i]);
    BIGNUM *x = BN_bin2bn(bytes, sizeof(bytes), NULL);
    assert(x);
    bool canonical = BN_cmp(x, p) < 0;
    uint8_t actual = regscript_p521_limbs_canonical(words[0], words[1], words[2],
        words[3], words[4], words[5], words[6], words[7], words[8]);
    assert(actual == (uint8_t)canonical);
    if (canonical) {
        for (unsigned i = 0; i < 9; ++i) {
            uint64_t even = regscript_p521_even_y_limb(words[8], words[i], (uint8_t)(8 - i));
            encode_word(bytes + 8 * i, even);
        }
        BIGNUM *y = BN_bin2bn(bytes, sizeof(bytes), NULL);
        assert(y);
        if (BN_is_odd(x)) assert(BN_sub(x, p, x));
        assert(BN_cmp(y, x) == 0);
        BN_free(y);
    }
    BN_free(x);
}

int main(void)
{
    assert(regscript_limb_mul_add(UINT32_MAX, UINT32_MAX, UINT32_MAX, UINT32_MAX) == UINT64_MAX);
    assert(regscript_limb_sub(0, UINT32_MAX, 1) == 0);
    assert(regscript_limb_sub(0, 0, 0) == (UINT64_C(1) << 32));
    assert(regscript_limb_cancel(UINT32_MAX, UINT32_MAX) == 1);
    for (unsigned w = 1; w <= RS_CURVE_MAX_BYTES; ++w) {
        uint8_t wire[1 + 6 * RS_CURVE_MAX_BYTES] = {w};
        memset(wire + 1, 0xff, w);  /* Exercise the full radix and composite moduli. */
        wire[3*w] = 1;
        wire[5*w] = 1;
        wire[6*w] = 2;
        RsSpan descriptor = {wire, 1 + 6*w};
        assert(rs_explicit_domain(descriptor));
        assert(rs_native_domain(NULL, descriptor));
        assert(!rs_native_domain(NULL, (RsSpan){wire, descriptor.len - 1}));
        wire[3*w] = 2;
        assert(!rs_explicit_domain(descriptor));
        assert(!rs_native_domain(NULL, descriptor));
    }
    BN_CTX *ctx = BN_CTX_new();
    assert(ctx);
    assert(check(ctx, (Domain){1, 17, 2, 2, 5, 1, 19}));
    assert(check(ctx, (Domain){1, 17, 0, 0, 0, 0, 2})); /* Singular. */
    assert(check(ctx, (Domain){1, 15, 0, 1, 0, 1, 18})); /* Composite modulus. */
    assert(!check(ctx, (Domain){1, 17, 2, 2, 5, 2, 19}));
    assert(!check(ctx, (Domain){1, 17, 17, 0, 0, 0, 2}));
    assert(!check(ctx, (Domain){1, 17, 0, 17, 0, 0, 2}));
    assert(!check(ctx, (Domain){1, 17, 0, 0, 17, 0, 2}));
    assert(!check(ctx, (Domain){1, 17, 0, 0, 0, 17, 2}));
    assert(!check(ctx, (Domain){2, 257, 0, 1, 0, 1, 65536}));
    assert(!check(ctx, (Domain){2, 17, 2, 2, 5, 1, 19}));
    assert(!check(ctx, (Domain){1, 17, 2, 2, 5, 1, 1}));
    assert(!check(ctx, (Domain){0, 17, 2, 2, 5, 1, 19}));
    assert(!check(ctx, (Domain){5, 17, 2, 2, 5, 1, 19}));
    uint32_t moduli[] = {0, 1, 3, 4, 5, 255, 256, 257, 65535, 65536, 65537,
                         0xffffff, 0x1000000, 0x1000001, UINT32_MAX - 4, UINT32_MAX};
    for (unsigned w = 1; w <= 4; ++w) {
        for (size_t i = 0; i < sizeof(moduli) / sizeof(*moduli); ++i) {
            uint32_t p = moduli[i];
            check(ctx, (Domain){(uint8_t)w, p, 0, 1, 0, 1, 2});
            check(ctx, (Domain){(uint8_t)w, p, UINT32_MAX, UINT32_MAX - 68,
                                UINT32_MAX, UINT32_MAX, UINT32_MAX});
        }
    }
    BN_CTX_free(ctx);

    BIGNUM *p = BN_new();
    assert(p && BN_set_bit(p, 521) && BN_sub_word(p, 1));
    uint64_t words[9] = {0};
    p521_limbs(words, p);
    words[8] = 1;
    p521_limbs(words, p);
    for (unsigned i = 1; i < 9; ++i) words[i] = UINT64_MAX;
    words[0] = 0x1ff;
    p521_limbs(words, p);
    for (unsigned i = 0; i < 9; ++i) {
        --words[i];
        p521_limbs(words, p);
        ++words[i];
    }
    memset(words, 0, sizeof(words));
    words[0] = 0x200;
    p521_limbs(words, p);
    words[0] = UINT64_MAX;
    p521_limbs(words, p);
    BN_free(p);
    puts("Extracted curve predicates agree with the native and OpenSSL test vectors.");
}
#endif
