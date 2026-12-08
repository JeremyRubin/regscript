/* Verify the study's Finney and P-521 Schnorr profiles using OpenSSL group arithmetic. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { W = 66 };

static int hex(const char *text, unsigned char *out, size_t width)
{
    if (strlen(text) != 2 * width) return 0;
    for (size_t i = 0; i < width; ++i) {
        unsigned char a = (unsigned char)text[2*i], b = (unsigned char)text[2*i+1];
        if (!isxdigit(a) || !isxdigit(b)) return 0;
        unsigned high = isdigit(a) ? a - '0' : tolower(a) - 'a' + 10;
        unsigned low = isdigit(b) ? b - '0' : tolower(b) - 'a' + 10;
        out[i] = (unsigned char)((high << 4) | low);
    }
    return 1;
}

static int challenge(size_t width, unsigned char result[W], const unsigned char rx[W],
                     const unsigned char pk[W], const unsigned char msg[32])
{
    char p521[] = "P2MR/P521-SHA256x3/v1/challenge/1";
    char finney[] = "P2MR/Finney384-SHA256x2/v1/challenge/1";
    char *label = width == 48 ? finney : p521;
    unsigned char tag[32], digest[32];
    for (int i = 0; i < (width == 48 ? 2 : 3); ++i) {
        SHA256_CTX sha;
        label[strlen(label) - 1] = (char)('1' + i);
        if (!SHA256((const unsigned char *)label, strlen(label), tag) || !SHA256_Init(&sha) ||
            !SHA256_Update(&sha, tag, 32) || !SHA256_Update(&sha, tag, 32) ||
            !SHA256_Update(&sha, rx, width) || !SHA256_Update(&sha, pk, width) ||
            !SHA256_Update(&sha, msg, 32) || !SHA256_Final(digest, &sha)) return 0;
        if (width == 48) memcpy(result + i * 32, digest, i == 0 ? 32 : 16);
        else if (i < 2) memcpy(result + 2 + 32 * i, digest, 32);
        else {
            result[0] = digest[0] >> 7;
            result[1] = (unsigned char)((digest[0] << 1) | (digest[1] >> 7));
        }
    }
    return 1;
}

static int verify(const EC_GROUP *group, BN_CTX *ctx, int width, const unsigned char pk[W],
                  const unsigned char msg[32], const unsigned char sig[2*W])
{
    unsigned char h[W];
    EC_POINT *point = EC_POINT_new(group), *nonce = EC_POINT_new(group);
    BN_CTX_start(ctx);
    BIGNUM *r = BN_CTX_get(ctx), *s = BN_CTX_get(ctx), *e = BN_CTX_get(ctx);
    BIGNUM *x = BN_CTX_get(ctx), *y = BN_CTX_get(ctx);
    const BIGNUM *n = EC_GROUP_get0_order(group), *p = EC_GROUP_get0_field(group);
    int valid = point && nonce && y && challenge(width, h, sig, pk, msg) &&
        BN_bin2bn(sig, width, r) && BN_bin2bn(sig + width, width, s) &&
        BN_bin2bn(pk, width, x) && BN_bin2bn(h, width, e) &&
        BN_cmp(x, p) < 0 && BN_cmp(r, p) < 0 && BN_cmp(s, n) < 0 &&
        EC_POINT_set_compressed_coordinates(group, point, x, 0, ctx) &&
        EC_POINT_invert(group, point, ctx) && BN_nnmod(e, e, n, ctx) &&
        EC_POINT_mul(group, nonce, s, point, e, ctx) &&
        EC_POINT_is_at_infinity(group, nonce) == 0 &&
        EC_POINT_get_affine_coordinates(group, nonce, x, y, ctx) &&
        BN_cmp(x, r) == 0 && !BN_is_odd(y);
    BN_CTX_end(ctx);
    EC_POINT_free(point); EC_POINT_free(nonce);
    return valid;
}

static uint64_t ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(EXIT_FAILURE);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static EC_GROUP *explicit_group(int bits, BN_CTX *ctx)
{
    EC_GROUP *group = NULL, *named = NULL;
    EC_POINT *gen = NULL;
    BN_CTX_start(ctx);
    BIGNUM *p = BN_CTX_get(ctx), *a = BN_CTX_get(ctx), *b = BN_CTX_get(ctx);
    BIGNUM *x = BN_CTX_get(ctx), *y = BN_CTX_get(ctx), *n = BN_CTX_get(ctx);
    int ok = n != NULL;
    if (ok && bits == 384) {
        ok = BN_set_bit(p, 384) && BN_sub_word(p, 225114369) && BN_set_word(a, 0) &&
             BN_set_word(b, 7) && BN_one(x) &&
             BN_hex2bn(&y, "74ca6fba6612e219b7e2e1100ca93b9ca808c90a692df81d671c842fceeaed9422614bee9aece32569bd9f8e6eef0065") &&
             BN_hex2bn(&n, "fffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71");
    } else if (ok) {
        named = EC_GROUP_new_by_curve_name(NID_secp521r1);
        ok = named && EC_GROUP_get_curve(named, p, a, b, ctx) &&
             EC_POINT_get_affine_coordinates(named, EC_GROUP_get0_generator(named), x, y, ctx) &&
             EC_GROUP_get_order(named, n, ctx);
    }
    if (ok) {
        group = EC_GROUP_new_curve_GFp(p, a, b, ctx);
        gen = group ? EC_POINT_new(group) : NULL;
        ok = gen && EC_POINT_set_affine_coordinates(group, gen, x, y, ctx) &&
             EC_GROUP_set_generator(group, gen, n, BN_value_one()) && EC_GROUP_check(group, ctx);
    }
    EC_POINT_free(gen);
    EC_GROUP_free(named);
    BN_CTX_end(ctx);
    if (!ok) {
        EC_GROUP_free(group);
        return NULL;
    }
    return group;
}

int main(int argc, char **argv)
{
    unsigned char pk[W], msg[32], sig[2*W];
    int width = argc > 1 && strcmp(argv[1], "finney") == 0 ? 48 : W;
    if ((argc != 5 && !(argc == 6 && strcmp(argv[5], "--time") == 0)) ||
        (strcmp(argv[1], "p521") && strcmp(argv[1], "explicit-p521") && strcmp(argv[1], "finney")) ||
        !hex(argv[2], pk, width) || !hex(argv[3], msg, 32) || !hex(argv[4], sig, 2*width)) {
        fputs("usage: oracle p521|explicit-p521|finney public-key-hex sighash-hex signature-hex [--time]\n", stderr);
        return 2;
    }
    BN_CTX *ctx = BN_CTX_new();
    EC_GROUP *group = !ctx ? NULL : strcmp(argv[1], "p521") == 0
        ? EC_GROUP_new_by_curve_name(NID_secp521r1) : explicit_group(width == 48 ? 384 : 521, ctx);
    int ok = group && ctx && verify(group, ctx, width, pk, msg, sig);
    if (ok && argc == 6) {
        for (int i = 0; i < 25; ++i) if (!verify(group, ctx, width, pk, msg, sig)) return 1;
        const int repeats = 500;
        for (int sample = 0; sample < 5; ++sample) {
            uint64_t start = ns();
            for (int i = 0; i < repeats; ++i)
                if (!verify(group, ctx, width, pk, msg, sig)) return 1;
            printf("%.2f us/verify\n", (double)(ns() - start) / (1000 * repeats));
        }
    }
    puts(ok ? "valid" : "invalid");
    BN_CTX_free(ctx); EC_GROUP_free(group);
    return ok ? 0 : 1;
}
