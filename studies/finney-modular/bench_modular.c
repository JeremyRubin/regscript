/* Wire-to-wire SUBMOD and MULMOD timing with OpenSSL, and one SHA-256 block. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAX_WIDTH = 520, CASES = 32, SAMPLES = 9 };
enum operation { SUB, MUL, SHA_BLOCK };

struct sample {
    unsigned char a[MAX_WIDTH], b[MAX_WIDTH], m[MAX_WIDTH];
};

struct engine {
    BN_CTX *ctx;
    BIGNUM *a, *b, *m, *out;
    SHA256_CTX sha;
    unsigned char wire[MAX_WIDTH];
};

static void check(int ok)
{
    if (!ok) {
        fputs("arithmetic, clock, or correctness check failed\n", stderr);
        exit(1);
    }
}

/* Fixed seed for reproducibility. Byte values have no security use. */
static uint32_t rng = 0x019863e7;
static unsigned char next_byte(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return (unsigned char)rng;
}

static void fill_cases(struct sample values[CASES], int width, int even)
{
    unsigned int low = 0u - 225114369u;
    for (int k = 0; k < CASES; ++k) {
        struct sample *v = &values[k];
        if (width == 48) {
            memset(v->m, 255, width);
            for (int j = 0; j < 4; ++j)
                v->m[width - 1 - j] = low >> (8 * j);
        } else {
            for (int j = 0; j < width; ++j)
                v->m[j] = next_byte();
            v->m[0] |= 0x80;
            v->m[width - 1] = (v->m[width - 1] & 0xfe) | !even;
        }
        for (int input = 0; input < 2; ++input) {
            unsigned char *p = input ? v->b : v->a;
            do {
                for (int j = 0; j < width; ++j)
                    p[j] = next_byte();
            } while (memcmp(p, v->m, width) >= 0);
        }
    }
}

/* Scratch allocation is reused. All three numbers are imported on every call.
 * The test uses an explicit positive modulus without primality assumptions. */
static int field(struct engine *e, const struct sample *v, int width, enum operation op)
{
    if (width < 1 || width > MAX_WIDTH || !v->m[0] ||
        !BN_bin2bn(v->a, width, e->a) || !BN_bin2bn(v->b, width, e->b) ||
        !BN_bin2bn(v->m, width, e->m) || BN_cmp(e->m, BN_value_one()) <= 0 ||
        BN_cmp(e->a, e->m) >= 0 || BN_cmp(e->b, e->m) >= 0)
        return 0;

    int ok = op == MUL ? BN_mod_mul(e->out, e->a, e->b, e->m, e->ctx)
                        : BN_mod_sub_quick(e->out, e->a, e->b, e->m);
    return ok && BN_bn2binpad(e->out, e->wire, width) == width;
}

static uint64_t nanos(void)
{
    struct timespec ts;
    check(clock_gettime(CLOCK_MONOTONIC, &ts) == 0);
    return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

static int order(const void *a, const void *b)
{
    double left = *(const double *)a, right = *(const double *)b;
    return (left > right) - (left < right);
}

static void run(struct engine *e, const struct sample *values, int width, enum operation op,
                unsigned int reps)
{
    for (unsigned int i = 0; i < reps; ++i) {
        const struct sample *v = &values[i % CASES];
        if (op == SHA_BLOCK)
            SHA256_Transform(&e->sha, v->a);
        else
            check(field(e, v, width, op));
    }
}

static void report(struct engine *e, const struct sample *values, int width, enum operation op,
                   unsigned int reps, const char *label)
{
    double readings[SAMPLES];
    run(e, values, width, op, reps / 10);
    for (int i = 0; i < SAMPLES; ++i) {
        const uint64_t start = nanos();
        run(e, values, width, op, reps);
        readings[i] = (double)(nanos() - start) / reps;
    }
    qsort(readings, SAMPLES, sizeof(*readings), order);
    printf("%-21s %7u   %8.2f  %8.2f  %8.2f\n", label, reps, readings[SAMPLES / 2],
           readings[0], readings[SAMPLES - 1]);
}

/* Compare the timed operations on every generated case with explicit exact
 * arithmetic and nonnegative remainder. Include negative-subtraction wrap. */
static void verify(struct engine *e, const struct sample *values, int width)
{
    BIGNUM *raw = BN_new(), *want = BN_new();
    unsigned char expected[MAX_WIDTH];
    check(raw && want);
    for (int i = 0; i < CASES; ++i) {
        for (int op = SUB; op <= MUL; ++op) {
            check(field(e, &values[i], width, op));
            check(op == MUL ? BN_mul(raw, e->a, e->b, e->ctx) : BN_sub(raw, e->a, e->b));
            check(BN_nnmod(want, raw, e->m, e->ctx));
            check(BN_bn2binpad(want, expected, width) == width);
            check(memcmp(expected, e->wire, width) == 0);
        }
    }
    struct sample bad = values[0];
    memcpy(bad.a, bad.m, width);
    check(!field(e, &bad, width, MUL));
    BN_free(raw);
    BN_free(want);
}

int main(void)
{
    struct sample values[CASES] = {0};
    struct engine e = {.ctx = BN_CTX_new(), .a = BN_new(), .b = BN_new(),
                       .m = BN_new(), .out = BN_new()};
    check(e.ctx && e.a && e.b && e.m && e.out && SHA256_Init(&e.sha));
    unsigned char empty_block[64] = {0x80}, digest[SHA256_DIGEST_LENGTH];
    SHA256_Transform(&e.sha, empty_block);
    check(SHA256((const unsigned char *)"", 0, digest) != NULL);
    for (size_t i = 0; i < sizeof(digest); ++i)
        check(digest[i] == (unsigned char)(e.sha.h[i / 4] >> (24 - 8 * (i % 4))));

    puts(OpenSSL_version(OPENSSL_VERSION));
    puts("case                     reps  median ns    min ns    max ns");
    fill_cases(values, 48, 0);
    verify(&e, values, 48);
    report(&e, values, 48, SHA_BLOCK, 1000000, "SHA256_Transform");
    report(&e, values, 48, SUB, 250000, "48-byte Finney SUB");
    report(&e, values, 48, MUL, 250000, "48-byte Finney MUL");
    for (int even = 0; even <= 1; ++even) {
        fill_cases(values, MAX_WIDTH, even);
        verify(&e, values, MAX_WIDTH);
        report(&e, values, MAX_WIDTH, SUB, 50000,
               even ? "520-byte even SUB" : "520-byte odd SUB");
        report(&e, values, MAX_WIDTH, MUL, 10000,
               even ? "520-byte even MUL" : "520-byte odd MUL");
    }
    BN_clear_free(e.a);
    BN_clear_free(e.b);
    BN_free(e.m);
    BN_clear_free(e.out);
    BN_CTX_free(e.ctx);
    return 0;
}
