// SPDX-License-Identifier: BSD-3-Clause
// Run bench_alu.py to generate the table and input streams.
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "alu_no_table.h"

// Inputs are already validated. Each decoder produces an operation ID,
// a destination and both decoded scalar tags, one byte in each field.
// The current format keeps its wire operation IDs. New formats use 0..9.
static const uint16_t groups[1024] = {
#include "alu_table.inc"
};

enum format { CURRENT, FOUR, GROUPED, CALCULATED, DIRECT };
enum { SAMPLES = 11, MIN_OPS = 8000000 };

static _Noreturn void fail(const char *message)
{
    fprintf(stderr, "%s\n", message);
    exit(EXIT_FAILURE);
}

static uint64_t now_ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("clock_gettime failed");
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static int compare(const void *a, const void *b)
{
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static inline uint32_t fields(uint32_t mode, const uint8_t *p, unsigned a, unsigned b)
{
    return (mode << 24) | ((p[0] & 15u) << 16) | (a << 8) | b;
}

// Keep the format switch outside every timed loop, including the larger
// arithmetic decoder. Clang otherwise leaves a call only on that path.
static inline __attribute__((always_inline)) uint32_t decode(const uint8_t *p, enum format format)
{
    unsigned x = p[1], y = p[2];
    if (format == CURRENT) return fields(x, p, y, p[3]);
    if (format == FOUR) return fields((x >> 7) | ((y >> 6) & 2), p, x & 127, y & 127);
    if (format == DIRECT) {
        if (x >= 192) return fields(x - 192, p, y, p[3]);
        return fields((x >> 6) * 4 + (y >> 6), p, x & 63, y & 63);
    }
    unsigned entry = format == CALCULATED ? calculated_group(x >> 3, y >> 3)
                                          : groups[(x >> 3) * 32 + (y >> 3)];
    unsigned a = ((entry >> 4) & 15) * 8 + (x & 7);
    unsigned b = (entry & 15) * 8 + (y & 7);
    return fields(entry >> 8, p, a == 15 ? 0x30 : a, b == 15 ? 0x30 : b);
}

static inline size_t width(const uint8_t *p, enum format format)
{
    return 3 + (format == CURRENT || (format == DIRECT && p[1] >= 192));
}

static inline __attribute__((always_inline)) uint64_t scan(const uint8_t *p, const uint8_t *end, enum format format)
{
    uint64_t sum = 0;
#ifdef __clang__
#pragma clang loop vectorize(disable) interleave(disable) unroll(disable)
#endif
    while (p < end) {
        sum += decode(p, format);
        p += width(p, format);
    }
    return sum;
}

// Specialize the loops so the format selection is outside the timed kernel.
static uint64_t stream(enum format format, const uint8_t *data, size_t bytes)
{
    if (format == CURRENT) return scan(data, data + bytes, CURRENT);
    if (format == FOUR) return scan(data, data + bytes, FOUR);
    if (format == GROUPED) return scan(data, data + bytes, GROUPED);
    if (format == CALCULATED) return scan(data, data + bytes, CALCULATED);
    return scan(data, data + bytes, DIRECT);
}

int main(int argc, char **argv)
{
    if (argc != 3 && (argc != 4 || strcmp(argv[3], "dump"))) {
        fail("usage: alu_bench current|four|grouped|calculated|direct STREAM_FILE [dump]");
    }
    enum format format;
    if (!strcmp(argv[1], "current")) format = CURRENT;
    else if (!strcmp(argv[1], "four")) format = FOUR;
    else if (!strcmp(argv[1], "grouped")) format = GROUPED;
    else if (!strcmp(argv[1], "calculated")) format = CALCULATED;
    else if (!strcmp(argv[1], "direct")) format = DIRECT;
    else fail("unknown ALU format");

    // Dump mode checks even the 28 unassigned slots, which never occur
    // in the prevalidated streams. Low selector bits are shared.
    if (argc == 4 && format == CALCULATED) {
        for (unsigned i = 0; i < 1024; ++i) {
            if (calculated_group(i / 32, i % 32) != groups[i]) fail("group mismatch");
        }
    }

    FILE *file = fopen(argv[2], "rb");
    if (!file || fseek(file, 0, SEEK_END)) fail("cannot open or seek stream");
    long length = ftell(file);
    if (length <= 0) fail("expected a nonempty stream");
    size_t bytes = (size_t)length;
    rewind(file);
    uint8_t *data = malloc(bytes);
    if (!data || fread(data, 1, bytes, file) != (size_t)bytes) fail("cannot read stream");
    fclose(file);

    size_t n = 0;
    for (size_t i = 0; i < bytes; ++n) {
        if (bytes - i < 3 || width(data + i, format) > bytes - i) fail("truncated instruction");
        if (argc == 4) {
            uint32_t value = decode(data + i, format);
            if (fwrite(&value, sizeof(value), 1, stdout) != 1) fail("cannot write decoded fields");
        }
        i += width(data + i, format);
    }
    if (argc == 4) {
        free(data);
        return 0;
    }
    size_t passes = 1 + (MIN_OPS - 1) / n;
    uint64_t samples[SAMPLES], checksum = stream(format, data, bytes);
    // Reload the pointer once per pass so repeated scans cannot be hoisted.
    const uint8_t *volatile source = data;
    for (size_t i = 0; i < SAMPLES; ++i) {
        uint64_t sum = 0, start = now_ns();
        for (size_t j = 0; j < passes; ++j) sum += stream(format, source, bytes);
        samples[i] = now_ns() - start;
        if (sum != passes * checksum) fail("inconsistent decode checksum");
    }
    free(data);
    qsort(samples, SAMPLES, sizeof(*samples), compare);
    printf("format=%s ops=%zu passes=%zu samples=%d ns_per_op=%.4f checksum=0x%" PRIx64 "\n",
           argv[1], n, passes, SAMPLES, (double)samples[SAMPLES / 2] / n / passes, checksum);
    return 0;
}
