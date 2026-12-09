/* Native BIP340SCHNORR oracle for registered curves and explicit parameters. */
#include "native_curve.h"
#include "curve_kernels.h"
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_WIDTH = 66, DOMAIN_FIELDS = 6 };

typedef struct {
    BIGNUM *x, *y, *z;
} Point;

/* Coordinates, coefficients and one are in Montgomery representation.
 * The modulus and claimed order are plain unsigned integers.
 */
typedef struct {
    BN_CTX *ctx;
    BN_MONT_CTX *mont;
    BIGNUM *p, *n, *a, *b, *one;
    Point g;
} Curve;

/* Each function owning a BN_CTX frame releases it at done. Invalid inputs
 * and arithmetic-backend failures are distinguished during verification. */
#define CHECK(expr) do { if (!(expr)) goto done; } while (0)

static Point new_point(BN_CTX *ctx)
{
    Point p;
    p.x = BN_CTX_get(ctx);
    p.y = BN_CTX_get(ctx);
    p.z = BN_CTX_get(ctx);
    return p;
}

static bool sum(const Curve *c, BIGNUM *r, const BIGNUM *a, const BIGNUM *b)
{
    return BN_mod_add_quick(r, a, b, c->p) == 1;
}

static bool sub(const Curve *c, BIGNUM *r, const BIGNUM *a, const BIGNUM *b)
{
    return BN_mod_sub_quick(r, a, b, c->p) == 1;
}

static bool mul(const Curve *c, BIGNUM *r, const BIGNUM *a, const BIGNUM *b)
{
    return BN_mod_mul_montgomery(r, a, b, c->mont, c->ctx) == 1;
}

static bool times_two(const Curve *c, BIGNUM *r, const BIGNUM *a)
{
    return BN_mod_lshift1_quick(r, a, c->p) == 1;
}

static bool identity(const Curve *c, Point r)
{
    BN_zero(r.x);
    BN_zero(r.z);
    return BN_copy(r.y, c->one) != NULL;
}

static bool copy(Point r, Point p)
{
    return BN_copy(r.x, p.x) && BN_copy(r.y, p.y) && BN_copy(r.z, p.z);
}

static bool as_mont(const Curve *c, BIGNUM *out, const BIGNUM *v)
{
    return BN_to_montgomery(out, v, c->mont, c->ctx) == 1;
}

static bool on_curve(const Curve *c, Point p)
{
    BN_CTX_start(c->ctx);
    BIGNUM *lhs = BN_CTX_get(c->ctx), *rhs = BN_CTX_get(c->ctx);
    bool ok = false;
    CHECK(rhs);
    CHECK(mul(c, lhs, p.y, p.y));
    CHECK(mul(c, rhs, p.x, p.x));
    CHECK(sum(c, rhs, rhs, c->a));
    CHECK(mul(c, rhs, rhs, p.x));
    CHECK(sum(c, rhs, rhs, c->b));
    ok = BN_cmp(lhs, rhs) == 0;
done:
    BN_CTX_end(c->ctx);
    return ok;
}

/* Load the same untrusted constants as LOADCURVE. The verifier makes no
 * assumption about the actual order of G or the primality of p or n.
 * A caller starts a BN_CTX frame to hold this curve until it is released.
 */
static bool load_curve(Curve *c, const unsigned char *domain, int w)
{
    BIGNUM *values[DOMAIN_FIELDS];
    for (int i = 0; i < DOMAIN_FIELDS; ++i) {
        values[i] = BN_CTX_get(c->ctx);
        if (!values[i] || !BN_bin2bn(domain + i * w, w, values[i])) return false;
    }
    c->p = values[0];
    c->n = values[5];
    if (!domain[0] || !BN_is_odd(c->p) || BN_is_one(c->p) || BN_is_word(c->p, 3) ||
        BN_is_zero(c->n) || BN_is_one(c->n)) return 0;
    for (int i = 1; i <= 4; ++i) if (BN_cmp(values[i], c->p) >= 0) return 0;
    c->mont = BN_MONT_CTX_new();
    if (!c->mont || !BN_MONT_CTX_set(c->mont, c->p, c->ctx)) return false;
    c->one = BN_CTX_get(c->ctx);
    if (!c->one) return false;
    CHECK(as_mont(c, c->one, BN_value_one()));
    c->a = values[1];
    c->b = values[2];
    CHECK(as_mont(c, c->a, c->a));
    CHECK(as_mont(c, c->b, c->b));
    c->g = (Point){values[3], values[4], c->one};
    CHECK(as_mont(c, c->g.x, c->g.x));
    CHECK(as_mont(c, c->g.y, c->g.y));
    return on_curve(c, c->g);
done:
    return false;
}

static bool point_double(const Curve *c, Point result, Point p)
{
    if (BN_is_zero(p.z) || BN_is_zero(p.y)) {
        return identity(c, result);
    }
    BN_CTX_start(c->ctx);
    BIGNUM *m = BN_CTX_get(c->ctx), *s = BN_CTX_get(c->ctx), *t = BN_CTX_get(c->ctx);
    BIGNUM *yy = BN_CTX_get(c->ctx), *x = BN_CTX_get(c->ctx), *y = BN_CTX_get(c->ctx);
    bool ok = false;
    CHECK(y);
    CHECK(mul(c, t, p.x, p.x));
    CHECK(times_two(c, m, t));
    CHECK(sum(c, m, m, t));
    CHECK(mul(c, t, p.z, p.z));
    CHECK(mul(c, t, t, t));
    CHECK(mul(c, t, t, c->a));
    CHECK(sum(c, m, m, t));                         /* 3X² + aZ⁴ */
    CHECK(mul(c, yy, p.y, p.y));
    CHECK(mul(c, s, p.x, yy));
    CHECK(times_two(c, s, s));
    CHECK(times_two(c, s, s));                       /* 4XY² */
    CHECK(mul(c, x, m, m));
    CHECK(times_two(c, t, s));
    CHECK(sub(c, x, x, t));
    CHECK(sub(c, y, s, x));
    CHECK(mul(c, y, m, y));
    CHECK(mul(c, t, yy, yy));
    CHECK(times_two(c, t, t));
    CHECK(times_two(c, t, t));
    CHECK(times_two(c, t, t));
    CHECK(sub(c, y, y, t));
    CHECK(mul(c, t, p.y, p.z));
    CHECK(times_two(c, result.z, t));
    CHECK(BN_copy(result.x, x) && BN_copy(result.y, y));
    ok = !BN_is_zero(result.z) || identity(c, result);
done:
    BN_CTX_end(c->ctx);
    return ok;
}

static bool point_add(const Curve *c, Point result, Point p, Point q)
{
    if (BN_is_zero(p.z)) return copy(result, q);
    if (BN_is_zero(q.z)) return copy(result, p);
    BN_CTX_start(c->ctx);
    BIGNUM *z1 = BN_CTX_get(c->ctx), *z2 = BN_CTX_get(c->ctx);
    BIGNUM *u = BN_CTX_get(c->ctx), *s = BN_CTX_get(c->ctx);
    BIGNUM *h = BN_CTX_get(c->ctx), *r = BN_CTX_get(c->ctx), *t = BN_CTX_get(c->ctx);
    BIGNUM *hhh = BN_CTX_get(c->ctx), *v = BN_CTX_get(c->ctx), *x = BN_CTX_get(c->ctx);
    bool ok = false;
    CHECK(x);
    CHECK(mul(c, z1, p.z, p.z));
    CHECK(mul(c, z2, q.z, q.z));
    CHECK(mul(c, u, p.x, z2));                       /* U1 */
    CHECK(mul(c, t, q.x, z1));
    CHECK(sub(c, h, t, u));                          /* H = U2 - U1 */
    CHECK(mul(c, z1, z1, p.z));
    CHECK(mul(c, z2, z2, q.z));
    CHECK(mul(c, s, p.y, z2));                       /* S1 */
    CHECK(mul(c, t, q.y, z1));
    CHECK(sub(c, r, t, s));                          /* r = S2 - S1 */
    if (BN_is_zero(h)) {
        ok = BN_is_zero(r) ? point_double(c, result, p) : identity(c, result);
        goto done;
    }
    CHECK(mul(c, t, h, h));
    CHECK(mul(c, v, u, t));
    CHECK(mul(c, hhh, h, t));
    CHECK(mul(c, x, r, r));
    CHECK(sub(c, x, x, hhh));
    CHECK(sub(c, x, x, v));
    CHECK(sub(c, x, x, v));
    CHECK(sub(c, t, v, x));
    CHECK(mul(c, t, t, r));
    CHECK(mul(c, s, s, hhh));
    CHECK(sub(c, result.y, t, s));
    CHECK(mul(c, t, p.z, q.z));
    CHECK(mul(c, result.z, t, h));
    CHECK(BN_copy(result.x, x) != NULL);
    ok = !BN_is_zero(result.z) || identity(c, result);
done:
    BN_CTX_end(c->ctx);
    return ok;
}

/* The first block is the BIP 340 challenge. Wider domains append tagged
 * expansion blocks and take the leftmost w bytes before reducing mod n.
 */
static bool challenge(BIGNUM *e, const BIGNUM *n, BN_CTX *ctx, int w,
                      const unsigned char *rx, const unsigned char *px,
                      const unsigned char msg[32])
{
    static const char tag0[] = "BIP0340/challenge";
    static const char expand[] = "RegisterScript/BIP340SCHNORR/expand";
    unsigned char input[64 + 1 + 2 * MAX_WIDTH + 32];
    unsigned char blocks[MAX_WIDTH + 31];
    for (int i = 0; i * 32 < w; ++i) {
        const char *tag = i == 0 ? tag0 : expand;
        CHECK(SHA256((const unsigned char *)tag, strlen(tag), input) != NULL);
        memcpy(input + 32, input, 32);
        size_t pos = 64;
        if (i) input[pos++] = (unsigned char)i;
        memcpy(input + pos, rx, w);
        memcpy(input + pos + w, px, w);
        memcpy(input + pos + 2 * w, msg, 32);
        CHECK(SHA256(input, pos + 2 * w + 32, blocks + 32 * i) != NULL);
    }
    return BN_bin2bn(blocks, w, e) && BN_nnmod(e, e, n, ctx);
done:
    return false;
}

static int lift_even(const Curve *c, Point q)
{
    if (BN_cmp(q.x, c->p) >= 0 || !BN_is_bit_set(c->p, 1)) return 0;
    BN_CTX_start(c->ctx);
    BIGNUM *rhs = BN_CTX_get(c->ctx), *base = BN_CTX_get(c->ctx), *exp = BN_CTX_get(c->ctx);
    int ok = -1;
    CHECK(exp);
    CHECK(as_mont(c, q.x, q.x));
    CHECK(mul(c, rhs, q.x, q.x));
    CHECK(sum(c, rhs, rhs, c->a));
    CHECK(mul(c, rhs, rhs, q.x));
    CHECK(sum(c, rhs, rhs, c->b));
    CHECK(BN_from_montgomery(base, rhs, c->mont, c->ctx));
    CHECK(BN_copy(exp, c->p) && BN_add_word(exp, 1) && BN_rshift(exp, exp, 2));
    CHECK(BN_mod_exp_mont(q.y, base, exp, c->p, c->ctx, c->mont));
    if (BN_is_odd(q.y)) CHECK(BN_sub(q.y, c->p, q.y));
    CHECK(as_mont(c, q.y, q.y));
    CHECK(BN_copy(q.z, c->one) != NULL);
    CHECK(mul(c, base, q.y, q.y));
    ok = BN_cmp(base, rhs) == 0;
done:
    BN_CTX_end(c->ctx);
    return ok;
}

static int equation(const Curve *c, int w, const unsigned char *key,
                    const unsigned char *signature, const unsigned char msg[32])
{
    BN_CTX_start(c->ctx);
    Point q = new_point(c->ctx), both = new_point(c->ctx), acc = new_point(c->ctx);
    BIGNUM *r = BN_CTX_get(c->ctx), *s = BN_CTX_get(c->ctx), *e = BN_CTX_get(c->ctx);
    BIGNUM *z = BN_CTX_get(c->ctx), *inv = BN_CTX_get(c->ctx), *t = BN_CTX_get(c->ctx);
    int ok = -1;
    CHECK(t);  /* BN_CTX_get also returns NULL after any preceding failure. */
    CHECK(BN_bin2bn(key, w, q.x) && BN_bin2bn(signature, w, r) &&
         BN_bin2bn(signature + w, w, s));
    if (BN_cmp(r, c->p) >= 0 || BN_cmp(s, c->n) >= 0) goto invalid;
    int lifted = lift_even(c, q);
    if (lifted < 0) goto done;
    if (!lifted) goto invalid;
    CHECK(challenge(e, c->n, c->ctx, w, signature, key, msg));
    BN_zero(t);
    CHECK(sub(c, q.y, t, q.y));
    CHECK(point_add(c, both, c->g, q));
    CHECK(identity(c, acc));
    Point terms[4] = {acc, q, c->g, both};
    int top = BN_num_bits(s) > BN_num_bits(e) ? BN_num_bits(s) : BN_num_bits(e);
    for (int i = top - 1; i >= 0; --i) {
        CHECK(point_double(c, acc, acc));
        int digit = 2 * BN_is_bit_set(s, i) + BN_is_bit_set(e, i);
        if (digit) CHECK(point_add(c, acc, acc, terms[digit]));
    }
    if (BN_is_zero(acc.z)) goto invalid;
    CHECK(BN_from_montgomery(z, acc.z, c->mont, c->ctx));
    CHECK(BN_gcd(t, z, c->p, c->ctx));
    if (!BN_is_one(t)) goto invalid;
    CHECK(BN_mod_inverse(inv, z, c->p, c->ctx));
    CHECK(as_mont(c, inv, inv));
    CHECK(mul(c, t, inv, inv));
    CHECK(mul(c, acc.x, acc.x, t));
    CHECK(mul(c, t, t, inv));
    CHECK(mul(c, acc.y, acc.y, t));
    CHECK(BN_from_montgomery(acc.x, acc.x, c->mont, c->ctx));
    CHECK(BN_from_montgomery(acc.y, acc.y, c->mont, c->ctx));
    ok = BN_cmp(r, acc.x) == 0 && !BN_is_odd(acc.y);
    goto done;
invalid:
    ok = 0;
done:
    BN_CTX_end(c->ctx);
    return ok;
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
    Curve field;
    EC_GROUP *p521;
    EC_POINT *public, *nonce;
};

void rs_native_curve_close(RsNativeCurve *c)
{
    if (!c) return;
    EC_POINT_free(c->nonce);
    EC_POINT_free(c->public);
    EC_GROUP_free(c->p521);
    BN_MONT_CTX_free(c->field.mont);
    if (c->field.ctx) {
        BN_CTX_end(c->field.ctx);
        BN_CTX_free(c->field.ctx);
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
    c->field.ctx = BN_CTX_new();
    if (!c->field.ctx) goto fail;
    BN_CTX_start(c->field.ctx);
    if (c->id == 1) {
        c->p521 = EC_GROUP_new_by_curve_name(NID_secp521r1);
        if (!c->p521) goto fail;
        c->public = EC_POINT_new(c->p521);
        c->nonce = EC_POINT_new(c->p521);
        if (!c->public || !c->nonce) goto fail;
    } else if (!load_curve(&c->field, desc->descriptor.data + 1, (int)c->width)) {
        goto fail;
    }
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

bool rs_native_curve_check(RsNativeCurve *c, RsSpan key, RsSpan sig, RsSpan msg, bool *valid)
{
    if (!c || !valid || key.len != c->width || sig.len != 2 * c->width || msg.len != 32)
        return false;
    int result;
    if (c->id == 0) {
        result = secp_verify(key, sig, msg);
    } else if (c->id == 1) {
        result = p521_verify(c->p521, c->public, c->nonce, c->field.ctx, key.data, sig.data, msg.data);
    } else {
        result = equation(&c->field, (int)c->width, key.data, sig.data, msg.data);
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
    RsCurve desc = {-1, width, descriptor};
    RsNativeCurve *c = rs_native_curve_open(&desc);
    if (!c) return false;
    rs_native_curve_close(c);
    return true;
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
    RsNativeCurve *c = rs_native_curve_open(desc);
    if (!c) return false;
    bool ok = rs_native_curve_check(c, key, sig, msg, valid);
    rs_native_curve_close(c);
    return ok;
}
