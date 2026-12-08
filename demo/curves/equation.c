/* Command-line replay and timing driver for the native curve verifier. */
#define _POSIX_C_SOURCE 200809L
#include "../../interpreter/native_curve.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAX_WIDTH = 66, DOMAIN_FIELDS = 6 };

static int nibble(char c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

static int read_hex(const char *str, unsigned char *dst, size_t n)
{
    if (strlen(str) != 2 * n) return 0;
    for (size_t i = 0; i < n; ++i) {
        int hi = nibble(str[2*i]), lo = nibble(str[2*i + 1]);
        if (hi < 0 || lo < 0) return 0;
        dst[i] = (unsigned char)(hi * 16 + lo);
    }
    return 1;
}

static uint64_t ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(3);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv)
{
    int timed = argc == 6 && strcmp(argv[5], "--time") == 0;
    if (argc != 5 && !timed) {
        fputs("usage: equation descriptor-hex|id:0|id:1 keyX sigRS message32 [--time]\n", stderr);
        return 2;
    }
    unsigned char descriptor[1 + DOMAIN_FIELDS * MAX_WIDTH], key[MAX_WIDTH];
    unsigned char signature[2 * MAX_WIDTH], message[32];
    int id = -1, w;
    if (strcmp(argv[1], "id:0") == 0) { id = 0; w = 32; }
    else if (strcmp(argv[1], "id:1") == 0) { id = 1; w = 66; }
    else {
        size_t n = strlen(argv[1]) / 2;
        if (!n || n > sizeof(descriptor) || !read_hex(argv[1], descriptor, n)) return 2;
        w = descriptor[0];
        if (!w || w > MAX_WIDTH || n != (size_t)(1 + DOMAIN_FIELDS * w)) return 2;
    }
    if (!read_hex(argv[2], key, w) || !read_hex(argv[3], signature, 2 * w) ||
        !read_hex(argv[4], message, sizeof(message))) return 2;
    RsCurve desc = {id, (unsigned)w, {NULL, 0}};
    if (id == -1) desc.descriptor = (RsSpan){descriptor, 1 + DOMAIN_FIELDS * (size_t)w};
    RsSpan pk = {key, (size_t)w}, sig = {signature, 2 * (size_t)w}, msg = {message, 32};
    RsNativeCurve *curve = rs_native_curve_open(&desc);
    bool valid = false;
    if (curve && !rs_native_curve_check(curve, pk, sig, msg, &valid)) goto failed;
    if (valid && timed) {
        for (int i = 0; i < 25; ++i)
            if (!rs_native_curve_check(curve, pk, sig, msg, &valid) || !valid) goto failed;
        const int repetitions = 150;
        for (int sample = 0; sample < 7; ++sample) {
            if (id < 0) {
                uint64_t start = ns();
                for (int i = 0; i < repetitions; ++i) {
                    RsNativeCurve *fresh = rs_native_curve_open(&desc);
                    if (!fresh) goto failed;
                    rs_native_curve_close(fresh);
                }
                printf("load_us=%.2f ", (double)(ns() - start) / (1000 * repetitions));
            }
            uint64_t start = ns();
            for (int i = 0; i < repetitions; ++i)
                if (!rs_native_curve_check(curve, pk, sig, msg, &valid) || !valid) goto failed;
            printf("verify_us=%.2f\n", (double)(ns() - start) / (1000 * repetitions));
        }
    }
    puts(valid ? "valid signature" : "invalid signature");
    rs_native_curve_close(curve);
    return valid ? 0 : 1;

failed:
    fputs("native arithmetic backend failed\n", stderr);
    rs_native_curve_close(curve);
    return 3;
}
