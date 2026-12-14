// SPDX-License-Identifier: BSD-3-Clause
// Usage: decode_bench STWO_GRAMMAR_ITEM STWO_DECODED_PROGRAM
#define _POSIX_C_SOURCE 200809L
#include "codec.h"

#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { BATCHES = 9, ITERATIONS = 16 };
static uint8_t item[RS_TRANSPORT_MAX_OUTPUT], expected[RS_TRANSPORT_MAX_OUTPUT];
static uint8_t output[RS_TRANSPORT_MAX_OUTPUT];
static size_t bit;
static bool (*volatile decode)(const uint8_t *, size_t, uint8_t *, size_t) = rs_transport_decode;

static void fail(const char *message)
{
    fprintf(stderr, "%s\n", message);
    exit(EXIT_FAILURE);
}

static size_t read_file(const char *name, uint8_t *dst)
{
    FILE *file = fopen(name, "rb");
    if (!file) fail("could not open fixture");
    const size_t n = fread(dst, 1, RS_TRANSPORT_MAX_OUTPUT, file);
    if (fgetc(file) != EOF || ferror(file) || !n) fail("invalid fixture length");
    fclose(file);
    return n;
}

static void put(unsigned value, unsigned width)
{
    if (bit + width > sizeof(item) * 8) fail("synthetic item exceeds buffer");
    while (width) {
        --width;
        item[bit / 8] |= ((value >> width) & 1U) << (7 - bit % 8);
        ++bit;
    }
}

static void literal(void)
{
    put(2, 2);
    put(0x50, 8);
}

// Both shapes begin with a two-byte rule, so each reference uses only
// its tag bit. Interleave seven literal octets per copy in the second
// shape to keep the item slightly shorter than its decoded program.
static size_t synthetic(size_t size, unsigned literals_per_copy)
{
    memset(item, 0, sizeof(item));
    memset(expected, 0x50, size);
    item[0] = 2;
    for (unsigned i = 0; i < 4; ++i) item[i + 1] = (uint8_t)(size >> (8 * i));
    bit = 40;
    put(3, 2);
    literal();
    literal();
    size_t produced = 2;
    while (produced < size) {
        for (unsigned i = 0; i < literals_per_copy && produced < size; ++i) {
            literal();
            ++produced;
        }
        if (size - produced >= 2) {
            put(0, 1);
            produced += 2;
        } else if (produced < size) {
            literal();
            ++produced;
        }
    }
    return (bit + 7) / 8;
}

static double now(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("clock_gettime failed");
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static int compare(const void *a, const void *b)
{
    const double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static void measure(const char *name, size_t encoded, size_t size)
{
    if (encoded < 5 || item[0] != 2) fail("invalid item header");
    uint32_t declared = 0;
    for (unsigned i = 0; i < 4; ++i) declared |= (uint32_t)item[i + 1] << (8 * i);
    if (declared != size || !decode(item + 5, encoded - 5, output, size) ||
        memcmp(expected, output, size)) fail("fixture did not round trip");
    const double warm_end = now() + 0.1;
    do {
        if (!decode(item + 5, encoded - 5, output, size)) fail("decoder rejected fixture");
    } while (now() < warm_end);
    printf("%s D=%zu item=%zu batch_ms=[", name, size, encoded);
    double samples[BATCHES];
    for (unsigned i = 0; i < BATCHES; ++i) {
        const double start = now();
        for (unsigned j = 0; j < ITERATIONS; ++j) {
            if (!decode(item + 5, encoded - 5, output, size)) fail("decoder rejected fixture");
        }
        samples[i] = 1000 * (now() - start) / ITERATIONS;
        printf("%s%.3f", i ? "," : "", samples[i]);
    }
    qsort(samples, BATCHES, sizeof(*samples), compare);
    printf("] median_ms=%.3f\n", samples[BATCHES / 2]);
}

int main(int argc, char **argv)
{
    if (argc != 3) fail("usage: decode_bench STWO_GRAMMAR_ITEM STWO_DECODED_PROGRAM");
    const size_t encoded = read_file(argv[1], item);
    const size_t size = read_file(argv[2], expected);
    measure("STWO", encoded, size);
    measure("two_byte_references", synthetic(4000000, 0), 4000000);
    measure("seven_literals_per_reference", synthetic(3000000, 7), 3000000);
}
