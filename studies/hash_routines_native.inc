/* Study-only SHA-256 instructions. Included by the disposable hash.c. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/sha.h>

#ifdef RS_TRIAL_CONTEXT_CACHE
static bool context_cached;
static uint8_t context_bytes[40];
static SHA256_CTX prepared_context;
void rs_trial_reset_context(void) { context_cached = false; }
#endif

static bool restore_hash_context(RsSpan bytes, SHA256_CTX *ctx, size_t *prefix)
{
    if (bytes.len != 40) return false;
#ifdef RS_TRIAL_CONTEXT_CACHE
    if (context_cached && memcmp(context_bytes, bytes.data, sizeof(context_bytes)) == 0) {
        *ctx = prepared_context;
        *prefix = ctx->Nl / 8;
        return true;
    }
#endif
    uint64_t absorbed;
    if (!read_integer((RsSpan){bytes.data + 32, 8}, &absorbed) || absorbed > 1024 ||
        absorbed % SHA256_CBLOCK != 0 || !SHA256_Init(ctx)) return false;
    for (size_t i = 0; i < 8; ++i) {
        uint64_t h;
        if (!read_integer((RsSpan){bytes.data + 4 * i, 4}, &h)) return false;
        ctx->h[i] = (SHA_LONG)h;
    }
    *prefix = (size_t)absorbed;
    ctx->Nl = (SHA_LONG)(8 * absorbed);
#ifdef RS_TRIAL_CONTEXT_CACHE
    memcpy(context_bytes, bytes.data, sizeof(context_bytes));
    prepared_context = *ctx;
    context_cached = true;
#endif
    return true;
}

static bool hash_prefix_trial(Machine *m, Reader *r, unsigned dst, bool finalize)
{
    SHA256_CTX ctx;
    uint8_t width = 0;
    size_t prefix = 0;
    if (finalize) {
        RsSpan encoded;
        if (!rs_operand(m, r, &encoded) || !rs_byte(r, &width) || !width || width > 32 ||
            !restore_hash_context(encoded, &ctx, &prefix)) return false;
    } else if (!SHA256_Init(&ctx)) return false;
    RsSpan parts[64];
    size_t count;
    if (!rs_segments(m, r, parts, &count)) return false;
    size_t length = total_length(parts, count);
    if (length > 1024 - prefix || (!finalize && length % SHA256_CBLOCK != 0) ||
        !debit(m, units(count, 8) + (finalize ? blocks(length) : length / SHA256_CBLOCK))) return false;
    for (size_t i = 0; i < count; ++i) {
        if (parts[i].len && !SHA256_Update(&ctx, parts[i].data, parts[i].len)) return false;
    }
    uint8_t result[40];
    if (finalize) {
        if (!SHA256_Final(result, &ctx)) return false;
        ++m->result.hash_calls;
        m->result.hash_blocks += (uint32_t)blocks(prefix + length);
    } else {
        for (size_t i = 0; i < 8; ++i) put_be(result + 4 * i, 4, ctx.h[i]);
        put_be(result + 32, 8, length);
        width = sizeof(result);
    }
    return rs_write_value(m, dst, (RsSpan){result, width});
}
