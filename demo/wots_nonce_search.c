/* Search private randomizers for the 27-, 28- and 29-chain WOTS profiles.
 * Input: 32-byte TapSighash followed by a private, uniform 16-byte start.
 * Output: one accepted 16-byte randomizer, written only on success.
 */
#define OPENSSL_API_COMPAT 0x10101000L
#include <openssl/sha.h>

#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct worker {
    const unsigned char *digest;
    unsigned char nonce[16];
    uint64_t first;
    unsigned lanes, target;
    atomic_bool *stop;
    bool found, failed;
};

static bool matches(const unsigned char hash[32], unsigned lanes, unsigned target)
{
    /* Check the cheap zero suffix before unpacking the first 16 bytes. */
    for (unsigned i = (lanes + 1) / 2; i < 16; ++i) {
        if (hash[i] != 0) return false;
    }
    if ((lanes & 1) && (hash[lanes / 2] & 15)) return false;
    unsigned sum = 0;
    for (unsigned i = 0; i < 16; ++i) sum += (hash[i] >> 4) + (hash[i] & 15);
    return sum == target;
}

static void store_be64(unsigned char out[8], uint64_t value)
{
    for (unsigned i = 8; i > 0; --i) {
        out[i - 1] = (unsigned char)value;
        value >>= 8;
    }
}

static void *search(void *arg)
{
    struct worker *w = arg;
    SHA256_CTX prefix;
    if (!SHA256_Init(&prefix) || !SHA256_Update(&prefix, w->digest, 32)) {
        w->failed = true;
    } else {
        /* Each worker covers one parity of the low 64 bits exactly once.
         * Unsigned addition wraps independently of the private high half.
         */
        uint64_t counter = w->first;
        do {
            if (((counter - w->first) & 8191) == 0 && atomic_load(w->stop)) break;
            store_be64(w->nonce + 8, counter);
            SHA256_CTX ctx = prefix;
            unsigned char hash[SHA256_DIGEST_LENGTH];
            if (!SHA256_Update(&ctx, w->nonce, 16) || !SHA256_Final(hash, &ctx)) {
                w->failed = true;
                break;
            }
            if (matches(hash, w->lanes, w->target)) {
                w->found = true;
                break;
            }
            counter += 2;
        } while (counter != w->first);
    }
    if (w->found || w->failed) atomic_store(w->stop, true);
    return NULL;
}

int main(int argc, char **argv)
{
    if (argc != 2 || (strcmp(argv[1], "27") && strcmp(argv[1], "28") &&
                      strcmp(argv[1], "29"))) {
        fputs("usage: wots_nonce_search 27|28|29\n", stderr);
        return 1;
    }
    unsigned lanes = (unsigned)strtoul(argv[1], NULL, 10);
    const unsigned targets[] = {276, 288, 295};
    unsigned char input[48];
    if (fread(input, 1, sizeof(input), stdin) != sizeof(input) ||
        fgetc(stdin) != EOF || ferror(stdin)) {
        fputs("expected exactly 48 input bytes\n", stderr);
        return 1;
    }

    uint64_t first = 0;
    for (unsigned i = 40; i < 48; ++i) first = (first << 8) | input[i];
    atomic_bool stop = false;
    struct worker w[2] = {0};
    for (unsigned i = 0; i < 2; ++i) {
        w[i].digest = input;
        memcpy(w[i].nonce, input + 32, 16);
        w[i].first = first + i;
        w[i].lanes = lanes;
        w[i].target = targets[lanes - 27];
        w[i].stop = &stop;
    }
    pthread_t thread;
    if (pthread_create(&thread, NULL, search, &w[1]) != 0) {
        fputs("could not start search thread\n", stderr);
        return 1;
    }
    search(&w[0]);
    if (pthread_join(thread, NULL) != 0 || w[0].failed || w[1].failed) {
        fputs("randomizer search failed\n", stderr);
        return 1;
    }
    for (unsigned i = 0; i < 2; ++i) {
        if (w[i].found) {
            return fwrite(w[i].nonce, 1, 16, stdout) == 16 && fflush(stdout) == 0 ? 0 : 1;
        }
    }
    fputs("exhausted all 64-bit counter values for this start\n", stderr);
    return 1;
}
