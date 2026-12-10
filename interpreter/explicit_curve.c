/* Fixed-capacity arithmetic for public verification operands over odd moduli. */
#include "explicit_curve.h"
#include "sha256.h"
#include "generated/curve_limb.h"

#include <string.h>

typedef RsCurveWord Word;
typedef RsCurvePoint Point;
typedef RsCurveField Field;

static const Word zero = {{0}}, one = {{1}};

static void copy(size_t limbs, Word *out, const Word *in)
{
    if (out != in) memcpy(out->limb, in->limb, limbs * sizeof(uint32_t));
}

static void from_be(Word *out, const uint8_t *bytes, size_t width)
{
    *out = zero;
    for (size_t i = 0; i < width; ++i)
        out->limb[i / 4] |= (uint32_t)bytes[width - 1 - i] << (8 * (i % 4));
}

static int compare(size_t limbs, const Word *a, const Word *b)
{
    for (size_t i = limbs; i-- > 0;) {
        if (a->limb[i] != b->limb[i]) return a->limb[i] < b->limb[i] ? -1 : 1;
    }
    return 0;
}

static bool equal(size_t limbs, const Word *a, const Word *b)
{
    return memcmp(a->limb, b->limb, limbs * sizeof(uint32_t)) == 0;
}

static uint32_t add(size_t limbs, Word *out, const Word *a, const Word *b)
{
    uint32_t carry = 0;
    for (size_t i = 0; i < limbs; ++i) {
        uint64_t t = (uint64_t)a->limb[i] + b->limb[i] + carry;
        out->limb[i] = (uint32_t)t;
        carry = (uint32_t)(t >> 32);
    }
    return carry;
}

static uint32_t sub(size_t limbs, Word *out, const Word *a, const Word *b)
{
    uint32_t borrow = 0;
    for (size_t i = 0; i < limbs; ++i) {
        uint64_t t = regscript_limb_sub(a->limb[i], b->limb[i], borrow);
        out->limb[i] = (uint32_t)t;
        borrow = 1u - (uint32_t)(t >> 32);
    }
    return borrow;
}

static void add_mod(size_t limbs, const Word *mod, Word *out, const Word *a, const Word *b)
{
    if (add(limbs, out, a, b) || compare(limbs, out, mod) >= 0)
        sub(limbs, out, out, mod);
}

static void plus(const Field *f, Word *out, const Word *a, const Word *b)
{
    add_mod(f->limbs, &f->p, out, a, b);
}

static void minus(const Field *f, Word *out, const Word *a, const Word *b)
{
    if (sub(f->limbs, out, a, b)) add(f->limbs, out, out, &f->p);
}

static void twice(const Field *f, Word *out, const Word *in)
{
    plus(f, out, in, in);
}

static bool odd(const Word *a) { return a->limb[0] & 1u; }

static unsigned bit(const Word *a, size_t i)
{
    return (a->limb[i / 32] >> (i % 32)) & 1u;
}

static size_t bits(size_t limbs, const Word *a)
{
    for (size_t i = limbs; i-- > 0;) {
        uint32_t digit = a->limb[i];
        if (!digit) continue;
        size_t n = i * 32;
        for (; digit; digit >>= 1) ++n;
        return n;
    }
    return 0;
}

static void halve(size_t limbs, Word *a, uint32_t carry)
{
    for (size_t i = limbs; i-- > 0;) {
        uint32_t digit = a->limb[i];
        a->limb[i] = (digit >> 1) | (carry << 31);
        carry = digit & 1u;
    }
}

/* With reduced inputs, the product is below p*R, where R is the limb radix
 * raised to the active limb count. REDC cancels each low digit, and at most
 * one subtraction brings the result back into [0, p). */
static void mul(const Field *f, Word *out, const Word *a, const Word *b)
{
    const size_t n = f->limbs;
    uint32_t product[2 * RS_CURVE_LIMBS + 1] = {0};
    for (size_t i = 0; i < n; ++i) {
        uint32_t carry = 0;
        for (size_t j = 0; j < n; ++j) {
            uint64_t t = regscript_limb_mul_add(a->limb[i], b->limb[j], product[i+j], carry);
            product[i+j] = (uint32_t)t;
            carry = (uint32_t)(t >> 32);
        }
        product[i+n] = carry;
    }
    for (size_t i = 0; i < n; ++i) {
        const uint32_t q = regscript_limb_cancel(product[i], f->factor);
        uint32_t carry = 0;
        for (size_t j = 0; j < n; ++j) {
            uint64_t t = regscript_limb_mul_add(q, f->p.limb[j], product[i+j], carry);
            product[i+j] = (uint32_t)t;
            carry = (uint32_t)(t >> 32);
        }
        for (size_t j = i + n; carry && j <= 2*n; ++j) {
            uint64_t t = (uint64_t)product[j] + carry;
            product[j] = (uint32_t)t;
            carry = (uint32_t)(t >> 32);
        }
    }
    memcpy(out->limb, product + n, n * sizeof(uint32_t));
    if (product[2*n] || compare(n, out, &f->p) >= 0)
        sub(n, out, out, &f->p);
}

static bool read_domain(RsExplicitCurve *curve, RsSpan descriptor)
{
    if (!descriptor.data || !descriptor.len) return false;
    unsigned w = descriptor.data[0];
    if (!w || w > RS_CURVE_MAX_BYTES || descriptor.len != 1u + 6u*w || !descriptor.data[1])
        return false;
    Field *f = &curve->field;
    curve->width = w;
    f->limbs = (w + 3u) / 4u;
    const uint8_t *fields = descriptor.data + 1;
    from_be(&f->p, fields, w);
    from_be(&curve->a, fields + w, w);
    from_be(&curve->b, fields + 2*w, w);
    from_be(&curve->generator.x, fields + 3*w, w);
    from_be(&curve->generator.y, fields + 4*w, w);
    from_be(&curve->order, fields + 5*w, w);
    const Word five = {{5}};
    if (!odd(&f->p) || compare(f->limbs, &f->p, &five) < 0 ||
        compare(f->limbs, &curve->order, &one) <= 0 ||
        compare(f->limbs, &curve->a, &f->p) >= 0 || compare(f->limbs, &curve->b, &f->p) >= 0 ||
        compare(f->limbs, &curve->generator.x, &f->p) >= 0 ||
        compare(f->limbs, &curve->generator.y, &f->p) >= 0) return false;

    /* For odd p, the initial inverse is correct modulo 2. Each update
     * doubles the number of correct bits. */
    uint32_t inverse = 1;
    for (unsigned i = 0; i < 5; ++i) inverse *= 2u - f->p.limb[0] * inverse;
    f->factor = 0u - inverse;

    /* Compare both sides with the same factor R^-2. This lets LOADCURVE
     * validate the generator without preparing Montgomery coordinates. */
    const Word *x = &curve->generator.x, *y = &curve->generator.y;
    Word lhs, rhs, t;
    mul(f, &lhs, y, y);
    mul(f, &lhs, &lhs, &one);
    mul(f, &rhs, x, x);
    mul(f, &rhs, &rhs, x);
    mul(f, &t, &curve->a, x);
    mul(f, &t, &t, &one);
    plus(f, &rhs, &rhs, &t);
    mul(f, &t, &curve->b, &one);
    mul(f, &t, &t, &one);
    plus(f, &rhs, &rhs, &t);
    return equal(f->limbs, &lhs, &rhs);
}

bool rs_explicit_domain(RsSpan descriptor)
{
    RsExplicitCurve curve;
    return read_domain(&curve, descriptor);
}

bool rs_explicit_prepare(RsExplicitCurve *curve, RsSpan descriptor)
{
    if (!read_domain(curve, descriptor)) return false;
    Field *f = &curve->field;
    f->one = one;
    for (size_t i = 0; i < 32*f->limbs; ++i) twice(f, &f->one, &f->one);
    f->r2 = f->one;
    for (size_t i = 0; i < 32*f->limbs; ++i) twice(f, &f->r2, &f->r2);
    mul(f, &curve->a, &curve->a, &f->r2);
    mul(f, &curve->b, &curve->b, &f->r2);
    mul(f, &curve->generator.x, &curve->generator.x, &f->r2);
    mul(f, &curve->generator.y, &curve->generator.y, &f->r2);
    curve->generator.z = f->one;
    return true;
}

/* A projective point with zero Z represents infinity, including over a
 * composite modulus. Point operations stay in Montgomery representation. */
static void copy_point(const Field *f, Point *out, const Point *p)
{
    copy(f->limbs, &out->x, &p->x);
    copy(f->limbs, &out->y, &p->y);
    copy(f->limbs, &out->z, &p->z);
}

static void point_double(const RsExplicitCurve *c, Point *out, const Point *p)
{
    const Field *f = &c->field;
    if (equal(f->limbs, &p->z, &zero) || equal(f->limbs, &p->y, &zero)) {
        out->z = zero;
        return;
    }
    Word m, s, t, yy, x, y;
    mul(f, &t, &p->x, &p->x);
    twice(f, &m, &t);
    plus(f, &m, &m, &t);
    mul(f, &t, &p->z, &p->z);
    mul(f, &t, &t, &t);
    mul(f, &t, &t, &c->a);
    plus(f, &m, &m, &t); /* 3X² + aZ⁴ */
    mul(f, &yy, &p->y, &p->y);
    mul(f, &s, &p->x, &yy);
    twice(f, &s, &s);
    twice(f, &s, &s); /* 4XY² */
    mul(f, &x, &m, &m);
    twice(f, &t, &s);
    minus(f, &x, &x, &t);
    minus(f, &y, &s, &x);
    mul(f, &y, &m, &y);
    mul(f, &t, &yy, &yy);
    twice(f, &t, &t);
    twice(f, &t, &t);
    twice(f, &t, &t);
    minus(f, &y, &y, &t);
    mul(f, &t, &p->y, &p->z);
    twice(f, &out->z, &t);
    copy(f->limbs, &out->x, &x);
    copy(f->limbs, &out->y, &y);
}

static void point_add(const RsExplicitCurve *c, Point *out, const Point *p, const Point *q)
{
    const Field *f = &c->field;
    if (equal(f->limbs, &p->z, &zero)) {
        copy_point(f, out, q);
        return;
    }
    if (equal(f->limbs, &q->z, &zero)) {
        copy_point(f, out, p);
        return;
    }
    Word z1, z2, u, s, h, r, t, hhh, v, x;
    mul(f, &z1, &p->z, &p->z);
    mul(f, &z2, &q->z, &q->z);
    mul(f, &u, &p->x, &z2);
    mul(f, &t, &q->x, &z1);
    minus(f, &h, &t, &u); /* U2 - U1 */
    mul(f, &z1, &z1, &p->z);
    mul(f, &z2, &z2, &q->z);
    mul(f, &s, &p->y, &z2);
    mul(f, &t, &q->y, &z1);
    minus(f, &r, &t, &s); /* S2 - S1 */
    if (equal(f->limbs, &h, &zero)) {
        if (equal(f->limbs, &r, &zero)) point_double(c, out, p);
        else out->z = zero;
        return;
    }
    mul(f, &t, &h, &h);
    mul(f, &v, &u, &t);
    mul(f, &hhh, &h, &t);
    mul(f, &x, &r, &r);
    minus(f, &x, &x, &hhh);
    minus(f, &x, &x, &v);
    minus(f, &x, &x, &v);
    minus(f, &t, &v, &x);
    mul(f, &t, &t, &r);
    mul(f, &s, &s, &hhh);
    minus(f, &out->y, &t, &s);
    mul(f, &t, &p->z, &q->z);
    mul(f, &out->z, &t, &h);
    copy(f->limbs, &out->x, &x);
}

static void power(const Field *f, Word *out, const Word *base, const Word *exp)
{
    Word acc = f->one;
    for (size_t i = bits(f->limbs, exp); i-- > 0;) {
        mul(f, &acc, &acc, &acc);
        if (bit(exp, i)) mul(f, &acc, &acc, base);
    }
    copy(f->limbs, out, &acc);
}

static bool lift_even(const RsExplicitCurve *c, Point *q)
{
    const Field *f = &c->field;
    if ((f->p.limb[0] & 3u) != 3u || compare(f->limbs, &q->x, &f->p) >= 0) return false;
    mul(f, &q->x, &q->x, &f->r2);
    Word rhs, square, exp = f->p;
    mul(f, &rhs, &q->x, &q->x);
    plus(f, &rhs, &rhs, &c->a);
    mul(f, &rhs, &rhs, &q->x);
    plus(f, &rhs, &rhs, &c->b);
    /* (p+1)/4 = floor(p/4)+1 for p = 3 mod 4. */
    halve(f->limbs, &exp, 0);
    halve(f->limbs, &exp, 0);
    add(f->limbs, &exp, &exp, &one);
    power(f, &q->y, &rhs, &exp);
    mul(f, &square, &q->y, &q->y);
    if (!equal(f->limbs, &square, &rhs)) return false;
    mul(f, &square, &q->y, &one);
    if (odd(&square)) minus(f, &q->y, &zero, &q->y);
    q->z = f->one;
    return true;
}

/* Maintain u = a*z and v = b*z modulo p while running binary GCD.
 * An odd modulus permits halving a residue by adding p before shifting. */
static bool inverse(const Field *f, Word *out, const Word *z)
{
    const size_t n = f->limbs;
    Word u, v = f->p, a = one, b = zero;
    copy(n, &u, z);
    while (!equal(n, &u, &one) && !equal(n, &v, &one)) {
        if (equal(n, &u, &zero) || equal(n, &v, &zero)) return false;
        if (!odd(&u)) {
            halve(n, &u, 0);
            halve(n, &a, odd(&a) ? add(n, &a, &a, &f->p) : 0);
        } else if (!odd(&v)) {
            halve(n, &v, 0);
            halve(n, &b, odd(&b) ? add(n, &b, &b, &f->p) : 0);
        } else if (compare(n, &u, &v) >= 0) {
            sub(n, &u, &u, &v);
            minus(f, &a, &a, &b);
        } else {
            sub(n, &v, &v, &u);
            minus(f, &b, &b, &a);
        }
    }
    copy(n, out, equal(n, &u, &one) ? &a : &b);
    return true;
}

static void reduce(size_t n, Word *out, const Word *value, const Word *mod)
{
    if (compare(n, value, mod) < 0) {
        copy(n, out, value);
        return;
    }
    Word acc = zero;
    for (size_t i = bits(n, value); i-- > 0;) {
        add_mod(n, mod, &acc, &acc, &acc);
        if (bit(value, i)) add_mod(n, mod, &acc, &acc, &one);
    }
    copy(n, out, &acc);
}

/* The first block is the BIP 340 challenge. Wider domains append tagged
 * expansion blocks and take the leftmost w bytes before reducing mod n.
 */
bool rs_schnorr_challenge(unsigned width, const uint8_t *r, const uint8_t *key,
                          const uint8_t *msg, uint8_t *out)
{
    static const char tag0[] = "BIP0340/challenge";
    static const char expand[] = "RegisterScript/BIP340SCHNORR/expand";
    unsigned char input[64 + 1 + 2 * RS_CURVE_MAX_BYTES + 32];
    unsigned char blocks[RS_CURVE_MAX_BYTES + 31];
    if (!width || width > RS_CURVE_MAX_BYTES) return false;
    for (unsigned i = 0; i * 32 < width; ++i) {
        const char *tag = i == 0 ? tag0 : expand;
        const RsSpan tag_span = {(const uint8_t *)tag, strlen(tag)};
        sha256_segments(&tag_span, 1, input);
        memcpy(input + 32, input, 32);
        size_t pos = 64;
        if (i) input[pos++] = (unsigned char)i;
        memcpy(input + pos, r, width);
        memcpy(input + pos + width, key, width);
        memcpy(input + pos + 2 * width, msg, 32);
        const RsSpan transcript = {input, pos + 2 * width + 32};
        sha256_segments(&transcript, 1, blocks + 32 * i);
    }
    memcpy(out, blocks, width);
    return true;
}

bool rs_explicit_check(const RsExplicitCurve *curve, RsSpan key, RsSpan sig, RsSpan msg,
                       bool *valid)
{
    const Field *f = &curve->field;
    unsigned w = curve->width;
    if (!valid || key.len != w || sig.len != 2*w || msg.len != 32) return false;
    *valid = false;
    Point q = {0}, both = {0}, acc = {0};
    Word r, s, e, z, inv, t;
    from_be(&q.x, key.data, w);
    from_be(&r, sig.data, w);
    from_be(&s, sig.data + w, w);
    if (compare(f->limbs, &r, &f->p) >= 0 || compare(f->limbs, &s, &curve->order) >= 0 ||
        !lift_even(curve, &q)) return true;

    uint8_t challenge[RS_CURVE_MAX_BYTES];
    if (!rs_schnorr_challenge(w, sig.data, key.data, msg.data, challenge)) return false;
    from_be(&t, challenge, w);
    reduce(f->limbs, &e, &t, &curve->order);
    minus(f, &q.y, &zero, &q.y);
    point_add(curve, &both, &curve->generator, &q);
    const Point *terms[] = {NULL, &q, &curve->generator, &both};
    size_t top = bits(f->limbs, &s), top_e = bits(f->limbs, &e);
    if (top_e > top) top = top_e;
    for (size_t i = top; i-- > 0;) {
        point_double(curve, &acc, &acc);
        unsigned digit = 2 * bit(&s, i) + bit(&e, i);
        if (digit) point_add(curve, &acc, &acc, terms[digit]);
    }
    if (equal(f->limbs, &acc.z, &zero)) return true;
    mul(f, &z, &acc.z, &one);
    if (!inverse(f, &inv, &z)) return true;
    mul(f, &inv, &inv, &f->r2);
    mul(f, &t, &inv, &inv);
    mul(f, &acc.x, &acc.x, &t);
    mul(f, &acc.x, &acc.x, &one);
    if (!equal(f->limbs, &r, &acc.x)) return true;
    mul(f, &t, &t, &inv);
    mul(f, &acc.y, &acc.y, &t);
    mul(f, &acc.y, &acc.y, &one);
    *valid = !odd(&acc.y);
    return true;
}
