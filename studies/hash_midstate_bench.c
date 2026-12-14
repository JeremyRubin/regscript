/* Replay committed SHA-256 messages with ordinary OpenSSL continuation. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/sha.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

struct message {
    const unsigned char *bytes, *digest;
    size_t len, chain_prefix, shared_slot;
    bool first_round;
};

int replay_hashes(const struct message *messages, size_t count,
                  const unsigned char *blocks, size_t slots,
                  unsigned mode, unsigned iterations, bool verify)
{
    bool per_chain = mode & 1, shared = mode & 2;
    SHA256_CTX *prefixes = slots && shared ? malloc(slots * sizeof(*prefixes)) : NULL;
    if (slots && shared && !prefixes) return 0;
    for (unsigned run = 0; run < iterations; ++run) {
        for (size_t i = 0; shared && i < slots; ++i) {
            SHA256_Init(&prefixes[i]);
            SHA256_Update(&prefixes[i], blocks + SHA256_CBLOCK * i, SHA256_CBLOCK);
        }
        SHA256_CTX chain;
        for (size_t i = 0; i < count; ++i) {
            const struct message *m = &messages[i];
            SHA256_CTX hash;
            size_t at = 0;
            if (per_chain && m->chain_prefix && !m->first_round) {
                hash = chain;
                at = m->chain_prefix;
            } else {
                if (shared && m->shared_slot && (!per_chain || !m->chain_prefix ||
                                                  m->chain_prefix >= SHA256_CBLOCK)) {
                    hash = prefixes[m->shared_slot - 1];
                    at = SHA256_CBLOCK;
                } else {
                    SHA256_Init(&hash);
                }
                if (per_chain && m->chain_prefix) {
                    SHA256_Update(&hash, m->bytes + at, m->chain_prefix - at);
                    chain = hash;
                    at = m->chain_prefix;
                }
            }
            unsigned char digest[SHA256_DIGEST_LENGTH];
            SHA256_Update(&hash, m->bytes + at, m->len - at);
            SHA256_Final(digest, &hash);
            if (verify && memcmp(digest, m->digest, sizeof(digest))) {
                free(prefixes);
                return 0;
            }
        }
    }
    free(prefixes);
    return 1;
}
