/* SPDX-License-Identifier: BSD-3-Clause */
/* Time the native leaf's digest service independently of VM dispatch. */
#define _POSIX_C_SOURCE 200809L
#include "../../interpreter/openssl_hash.h"
#include <stdio.h>
#include <time.h>

static uint64_t nanoseconds(void)
{
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) return 0;
    return (uint64_t)now.tv_sec * 1000000000 + (uint64_t)now.tv_nsec;
}

int main(void)
{
    const char *names[] = {"SHA256", "SHA1", "RIPEMD160"};
    const RsHash hashes[] = {RS_SHA256, RS_SHA1, RS_RIPEMD160};
    const size_t sizes[] = {32, 520};
    uint8_t input[520] = {0}, digest[32];
    unsigned checksum = 0;
    puts("sample,hash,bytes,calls,elapsed_ns");
    for (unsigned sample = 0; sample < 6; ++sample) {
        const unsigned count = sample ? 4000000 : 10000;
        for (unsigned slot = 0; slot < 6; ++slot) {
            unsigned index = (sample + slot) % 6;
            unsigned hash = index % 3;
            RsSpan message = {input, sizes[index / 3]};
            uint64_t start = nanoseconds();
            for (unsigned i = 0; i < count; ++i) {
                input[0] = (uint8_t)i;
                if (!rs_openssl_digest(NULL, hashes[hash], &message, 1, digest)) return 1;
                checksum += digest[0];
            }
            uint64_t finish = nanoseconds();
            if (!start || finish <= start) return 1;
            if (sample) printf("%u,%s,%zu,%u,%llu\n", sample, names[hash],
                               message.len, count, (unsigned long long)(finish - start));
        }
    }
    fprintf(stderr, "checksum %u\n", checksum);
    return 0;
}
