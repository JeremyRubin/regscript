/* SPDX-License-Identifier: BSD-3-Clause */
/* Time the SHA-256 service directly, excluding VM dispatch and operand reads. */
#define _POSIX_C_SOURCE 200809L
#include "../../interpreter/openssl_hash.h"
#include <stdio.h>
#include <string.h>
#include <time.h>

enum Method { HASH, CHAIN_CACHED, CHAIN_FULL };
static const char *const names[] = {"HASH", "CHAIN-cached", "CHAIN-full"};
enum { CHAIN_ROUNDS = 15, DIGEST_WIDTH = 16, COUNTER_WIDTH = 4 };

typedef struct {
    enum Method method;
    unsigned bytes, segments;
} Case;

static const Case cases[] = {
    {HASH, 0, 0}, {HASH, 32, 1}, {HASH, 55, 1}, {HASH, 56, 1},
    {HASH, 64, 1}, {HASH, 64, 8}, {HASH, 64, 64}, {HASH, 520, 1},
    {HASH, 1024, 2}, {HASH, 1024, 64},
    {CHAIN_CACHED, 64, 2}, {CHAIN_FULL, 64, 2},
    {CHAIN_CACHED, 64, 62}, {CHAIN_FULL, 64, 62},
    {CHAIN_CACHED, 520, 2}, {CHAIN_FULL, 520, 2},
};

static uint64_t thread_ns(void)
{
    struct timespec now;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &now) != 0) return 0;
    return (uint64_t)now.tv_sec * 1000000000 + (uint64_t)now.tv_nsec;
}

/* The full-preimage path uses the same span layout as digest_chain in
 * interpreter/hash.c when the optional native chain callback is absent. */
static bool evaluate(Case c, RsSpan parts[64], RsSpan initial, uint8_t out[32])
{
    if (c.method == HASH)
        return rs_openssl_digest(NULL, RS_SHA256, parts, c.segments, out);
    if (c.method == CHAIN_CACHED)
        return rs_openssl_chain(NULL, parts, c.segments, initial, 0, CHAIN_ROUNDS, COUNTER_WIDTH, out);

    uint8_t counter[COUNTER_WIDTH] = {0}, next[32];
    parts[c.segments] = (RsSpan){counter, sizeof(counter)};
    parts[c.segments + 1] = initial;
    for (unsigned i = 0; i < CHAIN_ROUNDS; ++i) {
        counter[COUNTER_WIDTH - 1] = (uint8_t)i;
        if (!rs_openssl_digest(NULL, RS_SHA256, parts, c.segments + 2, next)) return false;
        memcpy(out, next, DIGEST_WIDTH);
        parts[c.segments + 1] = (RsSpan){out, DIGEST_WIDTH};
    }
    return true;
}

int main(void)
{
    const unsigned case_count = sizeof(cases) / sizeof(cases[0]);
    uint8_t data[1024] = {0}, state[DIGEST_WIDTH] = {0}, out[32], expected[32];
    RsSpan initial = {state, sizeof(state)};
    unsigned checksum = 0;
    puts("sample,service,bytes,segments,rounds,calls,thread_ns");
    for (unsigned sample = 0; sample <= 7; ++sample) {
        for (unsigned pos = 0; pos < case_count; ++pos) {
            Case c = cases[(pos + sample) % case_count];
            RsSpan parts[64];
            for (unsigned i = 0; i < c.segments; ++i) {
                unsigned first = c.bytes * i / c.segments;
                unsigned end = c.bytes * (i + 1) / c.segments;
                parts[i] = (RsSpan){data + first, end - first};
            }
            RsSpan contiguous = {data, c.bytes};
            bool ok = c.method == HASH
                ? rs_openssl_digest(NULL, RS_SHA256, &contiguous, 1, expected)
                : rs_openssl_chain(NULL, &contiguous, 1, initial, 0, CHAIN_ROUNDS, COUNTER_WIDTH, expected);
            if (!ok || !evaluate(c, parts, initial, out) ||
                memcmp(expected, out, c.method == HASH ? 32 : DIGEST_WIDTH)) return 1;

            unsigned rounds = c.method == HASH ? 1 : CHAIN_ROUNDS;
            unsigned calls = (sample ? 150000 : 15000) / rounds;
            uint64_t start = thread_ns();
            for (unsigned i = 0; i < calls; ++i) {
                data[0] = state[0] = (uint8_t)i;
                if (!evaluate(c, parts, initial, out)) return 1;
                checksum += out[0];
            }
            uint64_t finish = thread_ns();
            if (!start || finish <= start) return 1;
            if (sample)
                printf("%u,%s,%u,%u,%u,%u,%llu\n", sample, names[c.method],
                       c.bytes, c.segments, rounds, calls, (unsigned long long)(finish - start));
        }
    }
    fprintf(stderr, "checksum %u\n", checksum);
    return 0;
}
