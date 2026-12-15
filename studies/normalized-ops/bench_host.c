/* Native host for the committed, annex-free normalized-ops fixtures.
 * Transaction aggregates have already been computed when a batch starts. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include "register_script.h"
#include <openssl/sha.h>
#include <string.h>

typedef struct {
    RsSpan root, sigmsg;
    uint8_t leaf[32];
} Context;

static SHA256_CTX tagged(const char *name)
{
    SHA256_CTX ctx;
    uint8_t tag[32];
    SHA256((const uint8_t *)name, strlen(name), tag);
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, tag, sizeof(tag));
    SHA256_Update(&ctx, tag, sizeof(tag));
    return ctx;
}

bool study_authenticate(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    Context *ctx = user;
    if (annex.len || !control.len || control.data[0] != 0xdb || (control.len - 1) % 32 ||
        program.len > RS_MAX_WITNESS || ctx->root.len != 32) return false;
    uint8_t header[6] = {RS_REGISTER_LEAF_VERSION};
    size_t length = 2;
    if (program.len < 253) {
        header[1] = (uint8_t)program.len;
    } else {
        unsigned width = program.len <= UINT16_MAX ? 2 : 4;
        header[1] = width == 2 ? 253 : 254;
        for (unsigned i = 0; i < width; ++i) header[length++] = (uint8_t)(program.len >> (8 * i));
    }
    SHA256_CTX hash = tagged("TapLeaf");
    SHA256_Update(&hash, header, length);
    SHA256_Update(&hash, program.data, program.len);
    SHA256_Final(ctx->leaf, &hash);

    uint8_t root[32];
    memcpy(root, ctx->leaf, 32);
    for (size_t pos = 1; pos < control.len; pos += 32) {
        const uint8_t *sibling = control.data + pos;
        bool first = memcmp(root, sibling, 32) < 0;
        hash = tagged("TapBranch");
        SHA256_Update(&hash, first ? root : sibling, 32);
        SHA256_Update(&hash, first ? sibling : root, 32);
        SHA256_Final(root, &hash);
    }
    return !memcmp(root, ctx->root.data, 32);
}

bool study_sighash(void *user, uint8_t flag, uint32_t site, uint8_t out[32])
{
    Context *ctx = user;
    if (flag != 0) return false;
    uint8_t epoch = 0, tail[5] = {0};
    for (unsigned i = 0; i < 4; ++i) tail[i + 1] = (uint8_t)(site >> (8 * i));
    SHA256_CTX hash = tagged("TapSighash");
    SHA256_Update(&hash, &epoch, 1);
    SHA256_Update(&hash, ctx->sigmsg.data, ctx->sigmsg.len);
    SHA256_Update(&hash, ctx->leaf, 32);
    SHA256_Update(&hash, tail, sizeof(tail));
    SHA256_Final(out, &hash);
    return true;
}

typedef bool (*Verify)(RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, RsResult *);

bool study_verify_batch(Verify verify, RsWorkspace *workspace, const RsVerifier *host,
                        const RsSpan *items, const RsResult *expected, unsigned iterations)
{
    for (unsigned i = 0; i < iterations; ++i) {
        RsResult result;
        if (!verify(workspace, host, items, 3, &result) ||
            result.spent != expected->spent || result.remaining != expected->remaining ||
            result.dispatches != expected->dispatches || result.hash_calls != expected->hash_calls ||
            result.hash_blocks != expected->hash_blocks) return false;
    }
    return true;
}

typedef bool (*Scan)(const uint8_t *, size_t, uint32_t *);

bool study_scan_batch(Scan scan, RsSpan program, uint32_t expected, unsigned iterations)
{
    for (unsigned i = 0; i < iterations; ++i) {
        uint32_t cost;
        if (!scan(program.data, program.len, &cost) || cost != expected) return false;
    }
    return true;
}

typedef bool (*HashScan)(const uint8_t *, size_t, uint32_t *, uint32_t *);

bool study_hash_scan_batch(HashScan scan, RsSpan program, uint32_t ops, uint32_t hashes, unsigned iterations)
{
    for (unsigned i = 0; i < iterations; ++i) {
        uint32_t a, b;
        if (!scan(program.data, program.len, &a, &b) || a != ops || b != hashes) return false;
    }
    return true;
}
