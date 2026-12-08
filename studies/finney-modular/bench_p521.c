/* Compare wire-to-wire field product and square kernels used by Register Script. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { WIDTH = 66, CASES = 32, ROUNDS = 9, REPS = 100000 };
enum method { GENERIC, FOLD, NIST };
enum { FINNEY_C = 225114369 };

struct field {
    int bits, width;
    unsigned char modulus[WIDTH];
    unsigned char a[CASES][WIDTH], b[CASES][WIDTH];
};
struct engine {
    BN_CTX *ctx;
    BIGNUM *a, *b, *p, *raw, *hi, *out, *finney;
    unsigned char wire[WIDTH];
};

static void check(int value)
{
    if (!value) {
        fputs("field operation, timing or correctness check failed\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static unsigned char sample_byte(void)
{
    static uint32_t x = UINT32_C(0x1697abcd);
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return (unsigned char)x;
}

static void inputs(struct field *f, int bits)
{
    f->bits = bits;
    f->width = (bits + 7) / 8;
    BIGNUM *p = BN_new();
    check(p && BN_set_bit(p, bits) && BN_sub_word(p, bits == 521 ? 1 : FINNEY_C));
    check(BN_bn2binpad(p, f->modulus, f->width) == f->width);
    BN_free(p);
    for (int i = 0; i < CASES; ++i) {
        for (int k = 0; k < 2; ++k) {
            unsigned char *v = k ? f->b[i] : f->a[i];
            do {
                for (int j = 0; j < f->width; ++j) v[j] = sample_byte();
                v[0] &= 255u >> (8 * f->width - bits);
            } while (memcmp(v, f->modulus, f->width) >= 0);
        }
    }
}

/* On the canonical input range the product is less than p squared.
 * With p=2^k-c, replace L+2^k*H with L+c*H. For c=1 one fold
 * is <2p. For Finney a second fold is <2^384+c^2<2p. */
static int fold(struct engine *e, int bits)
{
    if (!BN_copy(e->out, e->raw)) return 0;
    int rounds = bits == 521 ? 1 : 2;
    for (int i = 0; i < rounds && BN_num_bits(e->out) > bits; ++i) {
        if (!BN_rshift(e->hi, e->out, bits) || !BN_mask_bits(e->out, bits)) return 0;
        if (bits == 384 && !BN_mul_word(e->hi, FINNEY_C)) return 0;
        if (!BN_add(e->out, e->out, e->hi)) return 0;
    }
    return BN_cmp(e->out, e->p) < 0 || BN_sub(e->out, e->out, e->p);
}

static int field_op(struct engine *e, const struct field *f, int i, enum method method, int square)
{
    const int w = f->width;
    const unsigned char *a = f->a[i], *b = square ? a : f->b[i];
    if (!BN_bin2bn(f->modulus, w, e->p) || !BN_bin2bn(a, w, e->a) || !BN_bin2bn(b, w, e->b) ||
        !f->modulus[0] || BN_cmp(e->p, BN_value_one()) <= 0 ||
        BN_cmp(e->a, e->p) >= 0 || BN_cmp(e->b, e->p) >= 0) return 0;
    if (method != GENERIC) {
        const BIGNUM *expected = f->bits == 521 ? BN_get0_nist_prime_521() : e->finney;
        if (BN_cmp(e->p, expected) != 0) return 0;
    }
    if (!(square ? BN_sqr(e->raw, e->a, e->ctx) : BN_mul(e->raw, e->a, e->b, e->ctx))) return 0;
    int ok;
    if (method == GENERIC) ok = BN_nnmod(e->out, e->raw, e->p, e->ctx);
    else if (method == FOLD) ok = fold(e, f->bits);
    else ok = f->bits == 521 && BN_nist_mod_521(e->out, e->raw, e->p, e->ctx);
    return ok && BN_bn2binpad(e->out, e->wire, w) == w;
}

static void verify_case(struct engine *e, const struct field *f, int i, SHA256_CTX *transcript)
{
    unsigned char want[WIDTH];
    for (int square = 0; square < 2; ++square) {
        check(field_op(e, f, i, GENERIC, square));
        memcpy(want, e->wire, f->width);
        for (int m = FOLD; m <= (f->bits == 521 ? NIST : FOLD); ++m) {
            check(field_op(e, f, i, m, square) && memcmp(want, e->wire, f->width) == 0);
        }
        if (transcript) check(SHA256_Update(transcript, want, f->width));
    }
}

static void verify(struct engine *e, const struct field *f, SHA256_CTX *transcript)
{
    for (int i = 0; i < CASES; ++i) verify_case(e, f, i, transcript);
    struct field edge = *f;
    edge.modulus[f->width - 1] -= 2;
    for (int m = FOLD; m <= (f->bits == 521 ? NIST : FOLD); ++m)
        check(!field_op(e, &edge, 0, m, 0));
    edge = *f;
    memset(edge.a[0], 0, f->width);
    memset(edge.b[0], 0, f->width);
    verify_case(e, &edge, 0, NULL);
    memcpy(edge.a[0], f->modulus, f->width);
    --edge.a[0][f->width - 1];
    edge.b[0][f->width - 1] = 1;
    verify_case(e, &edge, 0, NULL);
    memcpy(edge.b[0], edge.a[0], f->width);
    verify_case(e, &edge, 0, NULL);
    memcpy(edge.a[0], f->modulus, f->width);
    for (int m = GENERIC; m <= (f->bits == 521 ? NIST : FOLD); ++m)
        check(!field_op(e, &edge, 0, m, 0));
}

static uint64_t ns(void)
{
    struct timespec ts;
    check(clock_gettime(CLOCK_MONOTONIC, &ts) == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static int order(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

int main(void)
{
    struct field fields[2];
    inputs(&fields[0], 384);
    inputs(&fields[1], 521);
    struct engine e = {BN_CTX_new(), BN_new(), BN_new(), BN_new(), BN_new(), BN_new(), BN_new(), BN_bin2bn(fields[0].modulus, 48, NULL), {0}};
    SHA256_CTX sha, transcript;
    unsigned char digest[32];
    check(e.ctx && e.a && e.b && e.p && e.raw && e.hi && e.out && e.finney);
    check(SHA256_Init(&sha) && SHA256_Init(&transcript));
    for (int i = 0; i < 2; ++i) verify(&e, &fields[i], &transcript);
    check(SHA256_Final(digest, &transcript));

    /* Python integers independently reproduce this digest of the 128
     * fixed-width results, serialized product first, then square. */
    static const unsigned char expected[32] = {
        0xc6, 0xdf, 0x07, 0x77, 0x65, 0x48, 0x89, 0x76,
        0x92, 0xcf, 0x26, 0xa8, 0xff, 0xcb, 0xf2, 0x0a,
        0xed, 0x41, 0x92, 0xf2, 0x3d, 0x3d, 0xac, 0xec,
        0xf3, 0x03, 0xb1, 0x15, 0xb3, 0x0f, 0x85, 0x2f,
    };
    check(memcmp(digest, expected, sizeof(digest)) == 0);

    enum { KERNELS = 11 };
    double samples[KERNELS][ROUNDS];
    const char *name[KERNELS] = {"Finney generic MUL", "Finney generic SQR", "Finney folded MUL", "Finney folded SQR",
                                "P-521 generic MUL", "P-521 generic SQR", "P-521 folded MUL", "P-521 folded SQR",
                                "P-521 NIST MUL", "P-521 NIST SQR", "SHA256_Transform"};
    for (int round = -1; round < ROUNDS; ++round) {
        /* Rotate the order to avoid consistently measuring one kernel first. */
        for (int n = 0; n < KERNELS; ++n) {
            int k = (n + round + 1) % KERNELS;
            int reps = k == 10 ? REPS * 5 : REPS;
            uint64_t start = ns();
            if (k == 10) {
                for (int j = 0; j < reps; ++j) SHA256_Transform(&sha, fields[1].a[j % CASES]);
            } else {
                int field = k >= 4;
                enum method m = (enum method)((k - 4 * field) / 2);
                for (int j = 0; j < reps; ++j) check(field_op(&e, &fields[field], j % CASES, m, k % 2));
            }
            if (round >= 0) samples[k][round] = (double)(ns() - start) / reps;
        }
    }
    puts(OpenSSL_version(OPENSSL_VERSION));
    printf("reference transcript ");
    for (size_t i = 0; i < sizeof(digest); ++i) printf("%02x", digest[i]);
    puts("\ncase                 median ns    min ns    max ns");
    for (int k = 0; k < KERNELS; ++k) {
        qsort(samples[k], ROUNDS, sizeof(double), order);
        printf("%-20s %8.2f  %8.2f  %8.2f\n", name[k], samples[k][ROUNDS / 2],
               samples[k][0], samples[k][ROUNDS - 1]);
    }
    BN_free(e.a); BN_free(e.b); BN_free(e.p); BN_free(e.raw); BN_free(e.hi); BN_free(e.out); BN_free(e.finney);
    BN_CTX_free(e.ctx);
    return 0;
}
