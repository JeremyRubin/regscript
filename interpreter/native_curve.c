/* Native BIP340SCHNORR oracle for registered curves and explicit parameters. */
#include "native_curve.h"
#include "curve_kernels.h"
#include "explicit_curve.h"
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_WIDTH = 66, DOMAIN_FIELDS = 6 };

#define CHECK(expr) do { if (!(expr)) goto done; } while (0)

static bool challenge(BIGNUM *e, const BIGNUM *n, BN_CTX *ctx, int w,
                      const unsigned char *rx, const unsigned char *px,
                      const unsigned char msg[32])
{
    uint8_t bytes[MAX_WIDTH];
    return rs_schnorr_challenge(w, rx, px, msg, bytes) &&
           BN_bin2bn(bytes, w, e) && BN_nnmod(e, e, n, ctx);
}

static int p521_verify(const EC_GROUP *group, EC_POINT *public, EC_POINT *nonce,
                       BN_CTX *ctx, const unsigned char *key,
                       const unsigned char *sig, const unsigned char msg[32])
{
    const int w = 66;
    const BIGNUM *n = EC_GROUP_get0_order(group), *p = EC_GROUP_get0_field(group);
    BN_CTX_start(ctx);
    BIGNUM *r = BN_CTX_get(ctx), *s = BN_CTX_get(ctx), *e = BN_CTX_get(ctx);
    BIGNUM *x = BN_CTX_get(ctx), *y = BN_CTX_get(ctx);
    BIGNUM *rhs = BN_CTX_get(ctx), *a = BN_CTX_get(ctx), *b = BN_CTX_get(ctx);
    int ok = -1;
    CHECK(b);
    CHECK(BN_bin2bn(sig, w, r) && BN_bin2bn(sig + w, w, s) && BN_bin2bn(key, w, x));
    if (BN_cmp(r, p) >= 0 || BN_cmp(s, n) >= 0 || BN_cmp(x, p) >= 0) goto invalid;
    /* Here p = 3 (mod 4). Checking the square distinguishes a nonresidue
     * from a backend failure without consulting OpenSSL's error queue. */
    CHECK(EC_GROUP_get_curve(group, NULL, a, b, ctx));
    CHECK(BN_mod_sqr(rhs, x, p, ctx));
    CHECK(BN_mod_add_quick(rhs, rhs, a, p));
    CHECK(BN_mod_mul(rhs, rhs, x, p, ctx));
    CHECK(BN_mod_add_quick(rhs, rhs, b, p));
    CHECK(BN_copy(a, p) && BN_add_word(a, 1) && BN_rshift(a, a, 2));
    CHECK(BN_mod_exp_mont(y, rhs, a, p, ctx, NULL));
    CHECK(BN_mod_sqr(b, y, p, ctx));
    if (BN_cmp(b, rhs)) goto invalid;
    if (BN_is_odd(y)) CHECK(BN_sub(y, p, y));
    CHECK(EC_POINT_set_affine_coordinates(group, public, x, y, ctx));
    CHECK(challenge(e, n, ctx, w, sig, key, msg));
    CHECK(EC_POINT_invert(group, public, ctx));
    CHECK(EC_POINT_mul(group, nonce, s, public, e, ctx));
    if (EC_POINT_is_at_infinity(group, nonce)) goto invalid;
    CHECK(EC_POINT_get_affine_coordinates(group, nonce, x, y, ctx));
    ok = BN_cmp(x, r) == 0 && !BN_is_odd(y);
    goto done;
invalid:
    ok = 0;
done:
    BN_CTX_end(ctx);
    return ok;
}

struct RsNativeCurve {
    int id;
    unsigned width;
    BN_CTX *ctx;
    RsExplicitCurve explicit_curve;
    EC_GROUP *p521;
    EC_POINT *public, *nonce;
};

void rs_native_curve_close(RsNativeCurve *c)
{
    if (!c) return;
    if (c->ctx) {
        EC_POINT_free(c->nonce);
        EC_POINT_free(c->public);
        EC_GROUP_free(c->p521);
        BN_CTX_end(c->ctx);
        BN_CTX_free(c->ctx);
    }
    free(c);
}

RsNativeCurve *rs_native_curve_open(const RsCurve *desc)
{
    if (!desc) return NULL;
    switch (desc->id) {
    case 0:
        if (desc->width != 32) return NULL;
        break;
    case 1:
        if (desc->width != 66) return NULL;
        break;
    case -1:
        if (!desc->width || desc->width > MAX_WIDTH || !desc->descriptor.data ||
            desc->descriptor.len != 1 + DOMAIN_FIELDS * desc->width ||
            desc->descriptor.data[0] != desc->width) return NULL;
        break;
    default: return NULL;
    }

    RsNativeCurve *c = calloc(1, sizeof(*c));
    if (!c) return NULL;
    c->id = desc->id;
    c->width = desc->width;
    if (c->id == 0) return c;
    if (c->id == -1) {
        if (!rs_explicit_prepare(&c->explicit_curve, desc->descriptor)) goto fail;
        return c;
    }
    c->ctx = BN_CTX_new();
    if (!c->ctx) goto fail;
    BN_CTX_start(c->ctx);
    c->p521 = EC_GROUP_new_by_curve_name(NID_secp521r1);
    if (!c->p521) goto fail;
    c->public = EC_POINT_new(c->p521);
    c->nonce = EC_POINT_new(c->p521);
    if (!c->public || !c->nonce) goto fail;
    return c;

fail:
    rs_native_curve_close(c);
    return NULL;
}

static bool secp_verify(RsSpan key, RsSpan sig, RsSpan msg)
{
    secp256k1_xonly_pubkey public;
    return secp256k1_xonly_pubkey_parse(secp256k1_context_static, &public, key.data) &&
           secp256k1_schnorrsig_verify(secp256k1_context_static, sig.data, msg.data, 32, &public);
}

static int explicit_verdict(const RsExplicitCurve *curve, RsSpan key, RsSpan sig, RsSpan msg)
{
    bool valid;
    return rs_explicit_check(curve, key, sig, msg, &valid) ? (int)valid : -1;
}

bool rs_native_curve_check(RsNativeCurve *c, RsSpan key, RsSpan sig, RsSpan msg, bool *valid)
{
    if (!c || !valid || key.len != c->width || sig.len != 2 * c->width || msg.len != 32)
        return false;
    int result;
    if (c->id == 0) {
        result = secp_verify(key, sig, msg);
    } else if (c->id == 1) {
        result = p521_verify(c->p521, c->public, c->nonce, c->ctx, key.data, sig.data, msg.data);
    } else {
        result = explicit_verdict(&c->explicit_curve, key, sig, msg);
    }
    if (result < 0) return false;
    *valid = result != 0;
    return true;
}

/* The caller checked that all six big-endian fields fit in the span and
 * each field is at most four bytes. */
static uint32_t field_word(const uint8_t *fields, unsigned width, unsigned index)
{
    const uint8_t *field = fields + index * width;
    uint32_t word = 0;
    for (unsigned i = 0; i < width; ++i) word = word * 256u + field[i];
    return word;
}

bool rs_native_domain(void *user, RsSpan descriptor)
{
    (void)user;
    if (!descriptor.len || !descriptor.data) return false;
    uint8_t width = descriptor.data[0];
    if (width && width <= 4) {
        if (descriptor.len != 1u + 6u * width) return false;
        const uint8_t *fields = descriptor.data + 1;
        return regscript_word_valid_domain(width, field_word(fields, width, 0), field_word(fields, width, 1),
                                           field_word(fields, width, 2), field_word(fields, width, 3),
                                           field_word(fields, width, 4), field_word(fields, width, 5));
    }
    return rs_explicit_domain(descriptor);
}

bool rs_native_schnorr(void *user, const RsCurve *desc, RsSpan key, RsSpan sig,
                       RsSpan msg, bool *valid)
{
    (void)user;
    /* libsecp256k1's verification context needs no per-call allocation. */
    if (desc && desc->id == 0) {
        if (desc->width != 32 || key.len != 32 || sig.len != 64 || msg.len != 32 || !valid)
            return false;
        *valid = secp_verify(key, sig, msg);
        return true;
    }
    if (desc && desc->id == -1) {
        RsExplicitCurve curve;
        if (!rs_explicit_prepare(&curve, desc->descriptor) || curve.width != desc->width) return false;
        return rs_explicit_check(&curve, key, sig, msg, valid);
    }
    RsNativeCurve *c = rs_native_curve_open(desc);
    if (!c) return false;
    bool ok = rs_native_curve_check(c, key, sig, msg, valid);
    rs_native_curve_close(c);
    return ok;
}
