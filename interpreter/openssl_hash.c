#include "openssl_hash.h"

/* OpenSSL's concrete hash contexts have fixed storage and can be copied
 * after a partial update, including the buffered tail and message length. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/sha.h>
#include <string.h>

static bool sha256_prefix(SHA256_CTX *ctx, const RsSpan *parts, size_t count)
{
    if (!SHA256_Init(ctx)) return false;
    for (size_t i = 0; i < count; ++i)
        if (parts[i].len && !SHA256_Update(ctx, parts[i].data, parts[i].len)) return false;
    return true;
}

bool rs_openssl_digest(void *user, const RsSpan *parts,
                       size_t count, uint8_t *out)
{
    (void)user;
    SHA256_CTX ctx;
    return sha256_prefix(&ctx, parts, count) && SHA256_Final(out, &ctx);
}

bool rs_openssl_chain(void *user, const RsSpan *prefix, size_t count, RsSpan state,
                      unsigned start, unsigned end, unsigned counter_width, uint8_t *out)
{
    (void)user;
    if (!counter_width || counter_width > 8 || !state.len || state.len > 32 ||
        start > end || end > 255)
        return false;
    uint8_t counter[8] = {0}, digest[32];
    SHA256_CTX prepared;
    if (start < end && !sha256_prefix(&prepared, prefix, count)) return false;
    memcpy(digest, state.data, state.len);
    for (unsigned i = start; i < end; ++i) {
        SHA256_CTX round = prepared;
        counter[counter_width - 1] = (uint8_t)i;
        if (!SHA256_Update(&round, counter, counter_width) ||
            !SHA256_Update(&round, digest, state.len) || !SHA256_Final(digest, &round))
            return false;
    }
    memcpy(out, digest, state.len);
    return true;
}
